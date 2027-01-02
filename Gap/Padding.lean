module
public import Gap.Comparison
public import Mathlib.Data.Fintype.Sum

@[expose] public section
noncomputable section
namespace Gap
open Finset
open scoped Classical


variable {T X U : Type} [Fintype T] [Fintype X] [Fintype U] [Nonempty T]

def push (i : T → U) (p : Law T) := p.bind fun x => Law.atom (i x)

omit [Nonempty T] in
theorem pushPrice (i : T → U) (d : Distance T) (e : Distance U)
    (iso : ∀ x y, e.D (i x) (i y) = d.D x y) (p r : Law T) :
    Plan.W e (push i p) (push i r) ≤ Plan.W d p r := by
  refine le_csInf (s := Set.range fun π : Plan p r => π.price d)
    ⟨_,Plan.independent p r,rfl⟩ ?_
  rintro _ ⟨π,rfl⟩
  let ρ : Plan (push i p) (push i r) := Plan.coupled π.joint
    (fun z => i z.1) (fun z => i z.2)
    (fun k => by simpa [push] using π.fst (fun x => k (i x)))
    (fun k => by simpa [push] using π.snd (fun x => k (i x)))
  exact (Plan.bound e ρ).trans (by simp [ρ,Plan.price,Plan.coupled,iso])

omit [Nonempty T] in
theorem pushAtom (i : T → U) (x : T) : push i (Law.atom x) = Law.atom (i x) := by
  unfold push Law.bind
  simp only [Law.atom_avg]

namespace Instance
variable (G : Instance X T)

def extend (e : Distance U) (strict : ∀ x y, x ≠ y → 0 < e.D x y) (i : T → U) :
    Instance X U where
  d := e
  strict := strict
  edges := G.edges
  pins := push (fun z => (z.1,i z.2)) G.pins
  L := G.L
  length := G.length

theorem retraction [Nonempty U] (e : Distance U)
    (strict : ∀ x y, x ≠ y → 0 < e.D x y) (i : T → U) (r : U → T)
    (iso : ∀ x y, e.D (i x) (i y) = G.d.D x y) (fix : ∀ x, r (i x) = x)
    (contract : ∀ x y, G.d.D (r x) (r y) ≤ e.D x y) :
    let H := G.extend e strict i
    G.I ≤ H.I ∧ H.E ≤ G.E ∧ G.P ≤ H.P := by
  let H := G.extend e strict i
  obtain ⟨t⟩ := ‹Nonempty T›
  have hl (f : X → T) : 0 ≤ G.integral f :=
    add_nonneg (G.edges.lower fun _ => G.d.pos _ _)
      (div_nonneg (G.pins.lower fun _ => G.d.pos _ _) G.length.le)
  refine ⟨?_,?_,?_⟩
  · refine le_csInf (s := Set.range H.integral) ⟨_,fun _ => i t,rfl⟩ ?_
    rintro _ ⟨f,rfl⟩
    have h : G.I ≤ G.integral (r ∘ f) := csInf_le (s := Set.range G.integral)
      ⟨0,by rintro _ ⟨g,rfl⟩; exact hl g⟩ ⟨_,rfl⟩
    apply h.trans
    simp only [integral,H,extend,push,Law.bind_avg,Law.atom_avg,Function.comp_apply]
    refine add_le_add (G.edges.mono fun _ => contract _ _)
      (div_le_div_of_nonneg_right (G.pins.mono ?_) G.length.le)
    intro z
    simpa only [fix] using contract (f z.1) (i z.2)
  · refine le_csInf (s := Set.range G.earth) ⟨_,fun _ => Law.atom t,rfl⟩ ?_
    rintro _ ⟨μ,rfl⟩
    apply (H.upper (fun x => push i (μ x))).trans
    unfold earth
    change G.edges.avg _ + (G.pins.bind _).avg _ / G.L ≤ _
    rw [Law.bind_avg]
    simp only [Law.atom_avg]
    refine add_le_add (G.edges.mono fun _ => pushPrice i G.d e iso _ _)
      (div_le_div_of_nonneg_right (G.pins.mono ?_) G.length.le)
    intro z
    have h := pushPrice i G.d e iso (μ z.1) (Law.atom z.2)
    rw [pushAtom] at h
    exact h
  · refine le_csInf (s := Set.range H.metric) ⟨_,H.extensionOf (fun _ => Law.atom (i t)),rfl⟩ ?_
    rintro _ ⟨m,rfl⟩
    let f := Sum.map (id : X → X) i
    let b := m.val
    let g : G.feasible := ⟨⟨fun x y => b.D (f x) (f y),fun _ => b.refl _,
      fun _ _ => b.symm _ _,fun _ _ _ => b.tri _ _ _⟩,fun x y =>
        (m.property (i x) (i y)).trans (iso x y)⟩
    have h : G.P ≤ G.metric g := csInf_le (s := Set.range G.metric)
      ⟨0,by rintro _ ⟨v,rfl⟩; exact G.metricPos v⟩ ⟨_,rfl⟩
    apply h.trans
    unfold metric
    change _ ≤ G.edges.avg _ + (G.pins.bind _).avg _ / G.L
    rw [Law.bind_avg]
    simp only [Law.atom_avg]
    exact le_rfl

def collapse (t : T) := Sum.elim (id : T → T) (fun _ : U => t)

def stem (x : T ⊕ U) : ℝ := Sum.elim (fun _ => 0) (fun _ => 1) x

def leaves (t : T) (U : Type) : Distance (T ⊕ U) where
  D x y := if x = y then 0 else stem x + G.d.D (collapse t x) (collapse t y) + stem y
  refl x := by simp
  symm x y := by
    rw [G.d.symm (collapse t x)]
    by_cases h : x = y
    · subst y; simp
    · rw [ite_eq_right h,ite_eq_right (Ne.symm h)]; ring
  tri x y z := by
    have hp (v : T ⊕ U) : 0 ≤ stem v := by cases v <;> simp [stem]
    by_cases xy : x = y
    · subst y; simp
    by_cases yz : y = z
    · subst z; simp
    rw [ite_eq_right xy,ite_eq_right yz]
    split
    · linarith [hp x,hp y,hp z,G.d.pos (collapse t x) (collapse t y),G.d.pos (collapse t y) (collapse t z)]
    · linarith [hp y,G.d.tri (collapse t x) (collapse t y) (collapse t z)]

omit [Nonempty T] [Fintype U] in
theorem leafStrict (t : T) (x y : T ⊕ U) (h : x ≠ y) : 0 < (G.leaves t U).D x y := by
  simp only [leaves,ite_eq_right h]
  have hh := G.d.pos (collapse t x) (collapse t y)
  cases x <;> cases y <;> simp [stem,collapse] at *
  · exact G.strict _ _ h
  all_goals linarith

def pad (t : T) (U : Type) [Fintype U] :=
  G.extend (G.leaves t U) (G.leafStrict t) Sum.inl

theorem padding (t : T) (U : Type) [Fintype U] :
    G.I ≤ (G.pad t U).I ∧ (G.pad t U).E ≤ G.E ∧ G.P ≤ (G.pad t U).P := by
  apply G.retraction _ _ _ (collapse t)
  · intro x y
    by_cases h : x = y
    · subst y; simp [Distance.refl]
    · simp [leaves,stem,collapse,h]
  · exact fun _ => rfl
  · intro x y
    have hp (v : T ⊕ U) : 0 ≤ stem v := by cases v <;> simp [stem]
    simp only [leaves]
    split
    · subst y; rw [G.d.refl]
    · linarith [hp x,hp y]
end Instance
end Gap
