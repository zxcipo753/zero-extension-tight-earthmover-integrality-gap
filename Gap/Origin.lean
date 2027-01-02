module
public import Gap.Chain
public import Gap.Graphs

@[expose] public section
noncomputable section
namespace Gap
open Finset Sum
open scoped Classical

variable {X T Y F U V : Type} [Fintype X] [Fintype T] [Fintype F] [Nonempty F]
  [Fintype U] [Fintype V]

namespace Law

theorem positivePoint (p : Law U) : ∃ i, 0 < p.w i := by
  by_contra! h
  have hh := sum_nonpos (s := univ) (fun i _ => h i)
  rw [p.total] at hh
  norm_num at hh

theorem bindSupport (p : Law U) (k : U → Law V) (v : V) :
    0 < (p.bind k).w v ↔ ∃ u, 0 < p.w u ∧ 0 < (k u).w v := by
  change 0 < ∑ u, p.w u * (k u).w v ↔ _
  constructor
  · intro h
    by_contra! hn
    apply h.not_ge
    apply sum_nonpos
    intro u _
    rcases (p.pos u).eq_or_lt with hu|hu
    · rw [← hu,zero_mul]
    · exact mul_nonpos_of_nonneg_of_nonpos hu.le (hn u hu)
  · rintro ⟨u,hu,hv⟩
    exact (mul_pos hu hv).trans_le (single_le_sum (f := fun i => p.w i * (k i).w v)
      (fun i _ => mul_nonneg (p.pos _) ((k i).pos _)) (mem_univ u))

theorem atomSupport (u v : U) : 0 < (atom u).w v ↔ u = v := by
  by_cases h : u = v <;> simp [atom,h]

theorem uniformPos (i : F) : 0 < (uniform F).w i := by
  simp only [uniform]
  positivity
end Law

namespace Stage
variable {R : X → X → Prop} {d : X → X → ℝ} {A : Stage X Y} {n : ℕ}

theorem support (ch : Chain F R d n A) (x y : Y) (h : A.adj x y)
    (e : X × X) (he : 0 < (A.pair x y).w e) : R e.1 e.2 := by
  induction ch with
  | base =>
    have eq := (Law.atomSupport (x,y) e).mp he
    subst e
    exact h
  | more prev D ih =>
    rw [Division.up,Law.bindSupport] at he
    obtain ⟨j,_,hj⟩ := he
    obtain ⟨i,_,hi⟩ := (Law.bindSupport _ _ _).mp hj
    exact ih _ _ (D.child x y h j j.isLt i.1 i.2) hi

theorem separation (ch : Chain F R d n A) (x y : Y) :
    q^n * A.dist x y ≤ (A.vertex x).avg (fun u => (A.vertex y).avg (fun v => d u v)) := by
  induction ch with
  | base => simp [start]
  | @more Y Z k A prev D ih =>
    simp only [Division.up,Law.bind_avg]
    apply Law.lower
    intro i
    rw [Law.commute]
    apply Law.lower
    intro j
    rw [pow_succ,mul_assoc]
    exact (mul_le_mul_of_nonneg_left (D.projection x y i j) (pow_pos qPos k).le).trans (ih _ _)

end Stage

/-- Geometry of the last lift, before the two experiments are averaged. -/
structure Origin (X T F : Type) [Fintype T] where
  d : Distance T
  strict : ∀ x y, x ≠ y → 0 < d.D x y
  L : ℝ
  length : 0 < L
  adj : X → X → Prop
  dist : X → X → ℝ
  corner : X → F → T
  injective : ∀ x, Function.Injective (corner x)
  walk : ∀ x y, adj x y → ∃ σ : Equiv.Perm F, ∀ i, d.D (corner x i) (corner y (σ i)) ≤ q
  diameter : ∀ x i j, d.D (corner x i) (corner x j) ≤ ((1000 : ℕ) : ℝ) * L
  projection : ∀ x y i j, q * dist x y ≤ d.D (corner x i) (corner y j)

namespace Origin
variable (O : Origin X T F)

def attach (x : X) := (Law.uniform F).bind fun i => Law.atom (x,O.corner x i)

def make (p : Law (X × X)) (v : Law X) : Instance X T :=
  ⟨O.d,O.strict,p,v.bind O.attach,O.L,O.length⟩

theorem corners (p : Law (X × X)) (v : Law X) (h : ∀ e, 0 < p.w e → O.adj e.1 e.2) :
    Nonempty ((O.make p v).Corners F) := by
  refine ⟨O.corner,fun e he => O.walk _ _ (h e he),?_⟩
  intro e he i
  obtain ⟨x,_,hx⟩ := (v.bindSupport O.attach e).mp he
  rw [attach,Law.bindSupport] at hx
  obtain ⟨j,_,hj⟩ := hx
  rw [Law.atomSupport] at hj
  subst e
  rw [← show ((1000 : ℕ) : ℝ) = 1000 by norm_num]
  exact O.diameter _ _ _

theorem twoPins [Nontrivial F] (p : Law (X × X)) (v : Law X) :
    ∃ x t u, t ≠ u ∧ 0 < (O.make p v).pins.w (x,t) ∧ 0 < (O.make p v).pins.w (x,u) := by
  obtain ⟨x,hx⟩ := v.positivePoint
  obtain ⟨i,j,ij⟩ := exists_pair_ne F
  have hp (k : F) : 0 < (O.make p v).pins.w (x,O.corner x k) := by
    apply (v.bindSupport O.attach _).mpr
    exact ⟨x,hx,(Law.bindSupport _ _ _).mpr
      ⟨k,Law.uniformPos k,(Law.atomSupport _ _).mpr rfl⟩⟩
  exact ⟨x,_,_,(O.injective x).ne ij,hp i,hp j⟩

theorem far (v : Law X) :
    q * v.avg (fun x => v.avg (fun y => O.dist x y)) ≤
      (v.bind O.attach).avg (fun p => (v.bind O.attach).avg (fun r => O.d.D p.2 r.2)) := by
  simp only [attach,Law.bind_avg,Law.atom_avg,← Law.mul]
  apply v.mono
  intro x
  apply Law.lower
  intro i
  apply v.mono
  intro y
  exact Law.lower _ (O.projection x y i)
end Origin

/-- A ball count at the top gives a lower bound for the independent pair experiment. -/
theorem topMean (d : F ⊕ F → F ⊕ F → ℝ) (L : ℝ) (hl : 0 < L) (hn : ∀ x y, 0 ≤ d x y)
    (cap : ∀ x, (univ.filter fun y => d x y ≤ L/16).card ≤ Fintype.card F) :
    L/32 ≤ (Law.uniform (F ⊕ F)).avg (fun x => (Law.uniform (F ⊕ F)).avg (d x)) := by
  let v := Law.uniform (F ⊕ F)
  apply v.lower
  intro x
  have h : v.avg (fun y => bit (d x y ≤ L/16)) ≤ 1/2 := by
    have hp : (0:ℝ) < Fintype.card (F ⊕ F) := by exact_mod_cast Fintype.card_pos
    apply le_of_mul_le_mul_left _ hp
    unfold v
    rw [uniformSum,sumBits,Fintype.card_sum,Nat.cast_add]
    linarith [show ((univ.filter fun y => d x y ≤ L/16).card : ℝ) ≤ Fintype.card F
      by exact_mod_cast cap x]
  have h' := v.mono (f := fun y => L/16 * (1 - bit (d x y ≤ L/16))) (g := d x)
    (fun y => by unfold bit; split <;> linarith [hn x y])
  rw [Law.mul,Law.sub,Law.const] at h'
  nlinarith
end Gap
