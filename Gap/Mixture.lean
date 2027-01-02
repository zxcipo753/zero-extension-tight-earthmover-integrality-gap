module
public import Gap.Law
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Algebra.Ring.Real

@[expose] public section
noncomputable section
namespace Gap
open Finset
open scoped Classical

variable {E Ω : Type} [Fintype E] [Fintype Ω]

theorem compactLaws (Ω : Type) [Fintype Ω] :
    IsCompact {p : Ω → ℝ | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1} := by
  apply IsCompact.of_isClosed_subset (isCompact_Icc (a := (0 : Ω → ℝ)) (b := 1))
  · have h : {p : Ω → ℝ | ∀ i, 0 ≤ p i} = ⋂ i, {p | 0 ≤ p i} := by ext; simp
    apply IsClosed.inter
    · change IsClosed {p : Ω → ℝ | ∀ i, 0 ≤ p i}
      rw [h]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    · exact isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
  · intro p hp
    exact ⟨hp.1,fun i => (single_le_sum (f := p) (fun j _ => hp.1 j) (mem_univ i)).trans_eq hp.2⟩

def blend (p : Law Ω) (w : Ω) (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1) : Law Ω where
  w i := (1-t)*p.w i + t*(Law.atom w).w i
  pos i := add_nonneg (mul_nonneg (sub_nonneg.mpr hu) (p.pos i)) (mul_nonneg ht (Law.pos _ _))
  total := by rw [sum_add_distrib,← mul_sum,← mul_sum,p.total,Law.total];ring

theorem blendAvg (p : Law Ω) (w : Ω) (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1) (f : Ω → ℝ) :
    (blend p w t ht hu).avg f = p.avg f + t*(f w-p.avg f) := by
  simp only [Law.avg,blend,add_mul,mul_assoc,sum_add_distrib,← mul_sum]
  change (1-t)*p.avg f + t*(Law.atom w).avg f = p.avg f + t*(f w-p.avg f)
  rw [Law.atom_avg]
  ring

theorem sqStep (x y t : ℝ) :
    max (x + t*y) 0 ^ 2 ≤ max x 0 ^ 2 + (2*t)*(max x 0*y) + t^2*y^2 := by
  rw [show max x 0 ^ 2 + (2*t)*(max x 0*y) + t^2*y^2 = (max x 0 + t*y)^2 by ring]
  rcases le_total (x + t*y) 0 with h|h
  · rw [max_eq_right h,zero_pow (by decide : 2 ≠ 0)]
    exact sq_nonneg _
  · rw [max_eq_left h]
    exact pow_le_pow_left₀ h (by linarith [le_max_left x (0:ℝ)]) _

/-- A weighted existence argument gives one law simultaneously controlling
every coordinate. The minimizer is taken on a finite probability simplex. -/
theorem mixture (c : Ω → E → ℝ) (b : ℝ)
    (weighted : ∀ g : E → ℝ, (∀ i, 0 ≤ g i) → ∃ w, ∑ i, g i * (c w i - b) ≤ 0) :
    ∃ p : Law Ω, ∀ i, p.avg (fun w => c w i) ≤ b := by
  obtain ⟨w₀,_⟩ := weighted (fun _ => 0) (fun _ => le_rfl)
  let loss := fun p : Ω → ℝ => ∑ i, max ((∑ w, p w * c w i) - b) 0 ^ 2
  have cont : Continuous loss := by
    apply continuous_finsetSum
    intro i _
    exact (((continuous_finsetSum _ (fun w _ => (continuous_apply w).mul
      (continuous_const (y := c w i)))).sub continuous_const).max continuous_const).pow _
  obtain ⟨v,hv,mn⟩ := (compactLaws Ω).exists_isMinOn
    ⟨(Law.atom w₀).w,(Law.atom w₀).pos,(Law.atom w₀).total⟩ cont.continuousOn
  let p : Law Ω := ⟨v,hv.1,hv.2⟩
  let x := fun i => p.avg (fun w => c w i) - b
  let z := fun i => max (x i) 0
  obtain ⟨w,hw⟩ := weighted z (fun i => le_max_right _ _)
  let y := fun i => c w i - p.avg (fun u => c u i)
  let A := ∑ i, z i ^ 2
  let B := ∑ i, y i ^ 2
  have hB : 0 ≤ B := sum_nonneg fun i _ => sq_nonneg _
  have neg : ∑ i, z i * y i ≤ -A := by
    rw [le_neg_iff_add_nonpos_left]
    unfold A
    rw [← sum_add_distrib]
    apply le_trans _ hw
    apply sum_le_sum
    intro i _
    have eq : y i = c w i - b - x i := by unfold y x; ring
    rw [eq]
    unfold z
    rcases le_total (x i) 0 with h|h
    · simp [max_eq_right h]
    · rw [max_eq_left h]
      exact le_of_eq (by ring)
  refine ⟨p,?_⟩
  intro i
  by_contra! hi
  have hA : 0 < A := by
    have hi' : 0 < z i := lt_of_lt_of_le (sub_pos.mpr hi) (le_max_left _ _)
    exact (pow_pos hi' 2).trans_le (single_le_sum (f := fun j => z j^2)
      (fun j _ => sq_nonneg _) (mem_univ i))
  let t := min 1 (A/(1+B))
  have ht : 0 < t := lt_min one_pos (by positivity)
  have ht' : t ≤ 1 := min_le_left _ _
  have hsmall : t*(1+B) ≤ A := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  let r := blend p w t ht.le ht'
  have opt : A ≤ loss r.w := mn (show r.w ∈ {p : Ω → ℝ | (∀ j, 0 ≤ p j) ∧ ∑ j, p j = 1}
    from ⟨r.pos,r.total⟩)
  have le : loss r.w ≤ A + 2*t*(∑ i, z i*y i) + t^2*B := by
    unfold A B
    rw [mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
    apply sum_le_sum
    intro j _
    change max (r.avg (fun u => c u j) - b) 0 ^ 2 ≤ _
    unfold r
    rw [blendAvg,show p.avg (fun u => c u j) + t * (c w j - p.avg (fun u => c u j)) - b =
      x j + t*y j by unfold x y;ring]
    exact sqStep _ _ _
  linarith only [opt,le,mul_le_mul_of_nonneg_left neg (show 0 ≤ 2*t by positivity),
    mul_le_mul_of_nonneg_left hsmall ht.le,mul_pos ht hA,sq_nonneg t]
end Gap
