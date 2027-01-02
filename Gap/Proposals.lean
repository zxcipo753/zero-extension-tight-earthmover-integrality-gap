module
public import Gap.Mesh
public import Gap.Mixture
public import Mathlib.Data.Fintype.Pi

@[expose] public section
noncomputable section
namespace Gap
open Finset
open scoped Classical

namespace IntervalMesh
variable {b : ℝ} {pts : Finset ℝ} (M : IntervalMesh 0 b pts)

theorem volume {x : ℝ} (hx : x ∈ pts) (lo : 0 ≤ x) (hi : x ≤ b) :
    ∑ i, (M.hi i - M.lo i) * bit (M.midPt i < x) = x := by
  have e (i) : (M.hi i - M.lo i) * bit (M.midPt i < x) =
      min (M.hi i) x - min (M.lo i) x := by
    have a := M.lo_lt_midPt i
    have c := M.midPt_lt_hi i
    rcases M.no_pt_inside hx i with h|h
    · simp [bit,show ¬ M.midPt i < x by linarith,min_eq_right h,
        min_eq_right (show x ≤ M.hi i by linarith)]
    · simp [bit,show M.midPt i < x by linarith,min_eq_left h,
        min_eq_left (show M.lo i ≤ x by linarith)]
  simp_rw [e]
  rw [M.sum_telescope (fun u => min u x),min_eq_right hi,min_eq_left lo,sub_zero]

theorem difference {x y : ℝ} (hx : x ∈ pts) (hy : y ∈ pts)
    (ax : 0 ≤ x) (bx : x ≤ b) (ay : 0 ≤ y) (by' : y ≤ b) :
    ∑ i, (M.hi i - M.lo i) * |bit (M.midPt i < x) - bit (M.midPt i < y)| = |x-y| := by
  rcases le_total y x with h|h
  · simp_rw [abs_of_nonneg (sub_nonneg.mpr h)]
    have e (i) := abs_of_nonneg (sub_nonneg.mpr (bit_mono
      (show M.midPt i < y → M.midPt i < x from fun a => a.trans_le h)))
    simp_rw [e,mul_sub,sum_sub_distrib,M.volume hx ax bx,M.volume hy ay by']
  · have e (i) := abs_of_nonpos (sub_nonpos.mpr (bit_mono
      (show M.midPt i < x → M.midPt i < y from fun a => a.trans_le h)))
    simp_rw [abs_of_nonpos (sub_nonpos.mpr h),e,mul_neg,mul_sub,sum_neg_distrib,
      sum_sub_distrib,M.volume hx ax bx,M.volume hy ay by']
end IntervalMesh

namespace Proposal
variable {V T : Type} [Fintype V] [Fintype T] [Nonempty T]

def Valid (p : V → T → ℝ) (f : V → T) :=
  ∀ v, 0 < ∑ t, p v t → 0 < p v (f v)

def mass (p : V → T → ℝ) (v : V) := ∑ t, p v t
def delta (p : V → T → ℝ) (x y : V) := ∑ t, |p x t - p y t|

omit [Fintype V] [Fintype T] [Nonempty T] in
theorem move (f : V → T) (x y : V) (t : T) (P : V → Prop) :
    bit ((if P x then t else f x) ≠ (if P y then t else f y)) - bit (f x ≠ f y) ≤
      |bit (P x) - bit (P y)| - bit (P x) * bit (f x ≠ f y) := by
  unfold bit
  by_cases a : P x <;> by_cases b : P y <;> simp [a,b] <;>
    split_ifs <;> norm_num

/-- Minimize weighted disagreement over supported labelings. Every shared
single-label proposal can only increase this minimum. Integrating those
inequalities and mixing the minimizers controls every pair at once. -/
theorem correlated (p : V → T → ℝ) (hp : ∀ v t, 0 ≤ p v t) :
    ∃ μ : Law {f : V → T // Valid p f}, ∀ x y,
      mass p x * μ.prob (fun f => f.val x ≠ f.val y) ≤ delta p x y := by
  inhabit T
  let Ω := {f : V → T // Valid p f}
  have init (x : V) : ∃ t, 0 < ∑ u, p x u → 0 < p x t := by
    by_cases h : 0 < ∑ u, p x u
    · by_contra! bad
      exact h.not_ge (sum_nonpos fun i _ => (bad i).2)
    exact ⟨default,fun a => (h a).elim⟩
  choose f hf using init
  have : Nonempty Ω := ⟨⟨f,hf⟩⟩
  let cost (w : Ω) (e : V × V) := bit (w.val e.1 ≠ w.val e.2)
  let c (w : Ω) (e : V × V) := mass p e.1 * cost w e - delta p e.1 e.2
  suffices ∃ μ : Law Ω, ∀ e, μ.avg (fun w => c w e) ≤ 0 by
    obtain ⟨μ,hμ⟩ := this
    refine ⟨μ,fun x y => ?_⟩
    have b := hμ (x,y)
    simp only [c,Law.sub,Law.const,Law.mul,sub_nonpos] at b
    exact b
  apply mixture
  intro g hg
  let obj (w : Ω) := ∑ e, g e * cost w e
  obtain ⟨w,_,opt⟩ := exists_min_image univ obj univ_nonempty
  refine ⟨w,?_⟩
  have gain (t : T) : 0 ≤ ∑ e : V × V,
      g e * (|p e.1 t - p e.2 t| - p e.1 t * cost w e) := by
    let b := 1 + ∑ v, p v t
    have hb : 0 < b := add_pos_of_pos_of_nonneg one_pos (sum_nonneg fun i _ => hp i t)
    let pts := univ.image (fun v => p v t)
    let M := IntervalMesh.build 0 b hb pts
    have mem (v) : p v t ∈ pts := mem_image_of_mem _ (mem_univ v)
    have cap (v) : p v t ≤ b := (single_le_sum (f := fun i => p i t)
      (fun i _ => hp i t) (mem_univ v)).trans (le_add_of_nonneg_left zero_le_one)
    let a (i : Fin M.n) (v : V) := M.midPt i < p v t
    let step (i : Fin M.n) : Ω :=
      ⟨fun v => if a i v then t else w.val v,fun v h => by
        dsimp only
        split
        · rename_i hi
          exact ((M.a_le_lo i).trans_lt (M.lo_lt_midPt i)).trans hi
        · exact w.property v h⟩
    let change (i : Fin M.n) (e : V × V) :=
      |bit (a i e.1) - bit (a i e.2)| - bit (a i e.1) * cost w e
    have m (i) : 0 ≤ ∑ e, g e * change i e := by
      have o := sub_nonneg.mpr (opt (step i) (mem_univ _))
      unfold obj at o
      rw [← sum_sub_distrib] at o
      apply o.trans
      apply sum_le_sum
      intro e _
      rw [← mul_sub]
      exact mul_le_mul_of_nonneg_left (move w.val e.1 e.2 t (a i)) (hg e)
    have total := sum_nonneg (s := univ) (fun i _ =>
      mul_nonneg (sub_nonneg.mpr (M.lo_lt_hi i).le) (m i))
    simp only [mul_sum] at total
    rw [sum_comm] at total
    apply total.trans_eq
    apply sum_congr rfl
    intro e _
    simp only [mul_left_comm (M.hi _ - M.lo _) (g e),← mul_sum]
    congr 1
    simp only [change,a,mul_sub,← mul_assoc,sum_sub_distrib,← sum_mul]
    rw [M.difference (mem _) (mem _) (hp _ t) (cap _) (hp _ t) (cap _),
      M.volume (mem _) (hp _ t) (cap _)]
  have s := sum_nonneg (s := univ) (fun t _ => gain t)
  rw [sum_comm] at s
  simp only [← mul_sum,sum_sub_distrib,← sum_mul] at s
  simp only [c,sub_zero,mass,delta,← neg_sub (∑ t, |p _ t - p _ t|),mul_neg,sum_neg_distrib]
  exact neg_nonpos.mpr s
end Proposal
end Gap
