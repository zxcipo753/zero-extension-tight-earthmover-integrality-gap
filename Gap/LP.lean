module
public import Gap.Transport
public import Gap.Descent

@[expose] public section
noncomputable section
namespace Gap
open Finset
open scoped Classical


open Sum
variable {T X : Type} [Fintype T] [Fintype X] [Nonempty T]

structure Instance (X T : Type) [Fintype X] [Fintype T] where
  d : Distance T
  strict : ∀ x y, x ≠ y → 0 < d.D x y
  edges : Law (X × X)
  pins : Law (X × T)
  L : ℝ
  length : 0 < L

namespace Instance
variable (G : Instance X T)

def integral (f : X → T) :=
  G.edges.avg (fun e => G.d.D (f e.1) (f e.2)) +
  G.pins.avg (fun e => G.d.D (f e.1) e.2) / G.L

def earth (μ : X → Law T) :=
  G.edges.avg (fun e => Plan.W G.d (μ e.1) (μ e.2)) +
  G.pins.avg (fun e => Plan.W G.d (μ e.1) (Law.atom e.2)) / G.L

def feasible := {m : Distance (X ⊕ T) // ∀ x y, m.D (inr x) (inr y) = G.d.D x y}

def metric (m : G.feasible) :=
  G.edges.avg (fun e => m.val.D (inl e.1) (inl e.2)) +
  G.pins.avg (fun e => m.val.D (inl e.1) (inr e.2)) / G.L

def I := sInf (Set.range G.integral)
def E := sInf (Set.range G.earth)
def P := sInf (Set.range G.metric)

def extensionOf (μ : X → Law T) : G.feasible :=
  let f := Sum.elim μ Law.atom
  let b := Plan.dual G.d
  ⟨⟨fun x y => b.D (f x) (f y),fun _ => b.refl _,fun _ _ => b.symm _ _,
    fun _ _ _ => b.tri _ _ _⟩,fun x y => Plan.onAtoms G.d x y⟩

omit [Nonempty T] in
theorem metricPos (m : G.feasible) : 0 ≤ G.metric m :=
  add_nonneg (G.edges.lower fun _ => m.val.pos _ _)
    (div_nonneg (G.pins.lower fun _ => m.val.pos _ _) G.length.le)

omit [Nonempty T] in
theorem earthBound (μ : X → Law T) : G.P ≤ G.earth μ := by
  have h : G.P ≤ G.metric (G.extensionOf μ) :=
    csInf_le (s := Set.range G.metric) ⟨0,by rintro _ ⟨m,rfl⟩;exact G.metricPos m⟩ ⟨_,rfl⟩
  exact h.trans (add_le_add (G.edges.mono fun e => Plan.dual_le G.d (μ e.1) (μ e.2))
    (div_le_div_of_nonneg_right (G.pins.mono fun e =>
      Plan.dual_le G.d (μ e.1) (Law.atom e.2)) G.length.le))

omit [Nonempty T] in
theorem upper (μ : X → Law T) : G.E ≤ G.earth μ :=
  csInf_le (s := Set.range G.earth) ⟨G.P,by rintro _ ⟨m,rfl⟩;exact G.earthBound m⟩ ⟨_,rfl⟩

theorem order : G.P ≤ G.E ∧ G.E ≤ G.I := by
  obtain ⟨t⟩ := ‹Nonempty T›
  constructor
  · refine le_csInf (s := Set.range G.earth) ⟨_,fun _ => Law.atom t,rfl⟩ ?_
    rintro _ ⟨μ,rfl⟩
    exact G.earthBound μ
  · refine le_csInf (s := Set.range G.integral) ⟨_,fun _ => t,rfl⟩ ?_
    rintro _ ⟨f,rfl⟩
    have h := G.upper (fun x => Law.atom (f x))
    simp only [earth,Plan.W_atoms] at h
    exact h

omit [Nonempty T] in
theorem positive (x : X) (t u : T) (hne : t ≠ u)
    (ht : 0 < G.pins.w (x,t)) (hu : 0 < G.pins.w (x,u)) : 0 < G.P := by
  let b := min (G.pins.w (x,t)) (G.pins.w (x,u))
  have hb : 0 < b := lt_min ht hu
  refine lt_of_lt_of_le (div_pos (mul_pos hb (G.strict t u hne))
    (mul_pos (by norm_num : (0 : ℝ) < 2) G.length)) ?_
  refine le_csInf (s := Set.range G.metric) ⟨_,G.extensionOf (fun _ => Law.atom t),rfl⟩ ?_
  rintro _ ⟨m,rfl⟩
  let cost := fun e : X × T => m.val.D (inl e.1) (inr e.2)
  have each (y) (hy : b ≤ G.pins.w (x,y)) :
      b * m.val.D (inl x) (inr y) ≤ G.pins.avg cost :=
    (mul_le_mul_of_nonneg_right hy (m.val.pos _ _)).trans
      (single_le_sum (f := fun e => G.pins.w e * cost e)
        (fun e _ => mul_nonneg (G.pins.pos _) (m.val.pos _ _)) (mem_univ (x,y)))
  have tr := m.val.tri (inr t) (inl x) (inr u)
  rw [m.property,m.val.symm (inr t)] at tr
  have hh : b * G.d.D t u / 2 ≤ G.pins.avg cost := by
    linarith [each t (min_le_left _ _),each u (min_le_right _ _),mul_le_mul_of_nonneg_left tr hb.le]
  rw [← div_div]
  exact (div_le_div_of_nonneg_right hh G.length.le).trans
    (le_add_of_nonneg_left (G.edges.lower fun _ => m.val.pos _ _))

omit [Nonempty T] in
theorem fractional (μ : X → Law T)
    (walk : ∀ e : X × X, 0 < G.edges.w e → ∃ π : Plan (μ e.1) (μ e.2), π.price G.d ≤ q)
    (fiber : ∀ e : X × T, 0 < G.pins.w e → ∃ π : Plan (μ e.1) (Law.atom e.2),
      π.price G.d ≤ 1000 * G.L) :
    G.E ≤ q + 1000 := by
  have avg {Y : Type} [Fintype Y] (p : Law Y) (f : Y → ℝ) (c : ℝ)
      (h : ∀ y, 0 < p.w y → f y ≤ c) : p.avg f ≤ c := by
    calc
      _ ≤ p.avg (fun _ => c) := sum_le_sum fun y _ => by
        rcases (p.pos y).eq_or_lt with e|e
        · simp [← e]
        · exact mul_le_mul_of_nonneg_left (h y e) e.le
      _ = _ := p.const _
  refine (G.upper μ).trans (add_le_add (avg G.edges _ _ ?_) ((div_le_iff₀ G.length).mpr
    (avg G.pins _ _ ?_)))
  · intro e he
    obtain ⟨π,h⟩ := walk e he
    exact (Plan.bound _ π).trans h
  · intro e he
    obtain ⟨π,h⟩ := fiber e he
    exact (Plan.bound _ π).trans h

end Instance
end Gap
