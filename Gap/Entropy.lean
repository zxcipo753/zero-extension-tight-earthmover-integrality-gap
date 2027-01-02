module
public import Gap.SparseLoad
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section
noncomputable section
namespace Gap
open Finset Real
open scoped Classical
namespace Base
variable {I : Type}

theorem subsetSum (s : Finset I) (r : ℝ) :
    ∑ t ∈ s.powerset, r^t.card = (1+r)^s.card := by
  simpa only [prod_const] using (prod_one_add (f := fun _ => r) s).symm

theorem expFour (a : ℕ) : exp a ≤ 4^a := by
  have h := exp_bound_div_one_sub_of_interval (x := 1/2) (by norm_num) (by norm_num)
  have b : exp 1 ≤ 4 := by
    rw [show (1:ℝ) = 1/2+1/2 by norm_num,exp_add]
    nlinarith [exp_pos (1/2)]
  rw [← mul_one (a:ℝ),exp_nat_mul]
  exact pow_le_pow_left₀ (exp_pos _).le b _

theorem countNear (s : Finset I) (a : ℕ) (hs : s.card = 100*a) :
    ((s.powerset.filter fun t => t.card ≤ 2*a).card:ℝ) ≤ (2^16:ℝ)^a := by
  let r := (1/32:ℝ)
  let Z := s.powerset.filter fun t => t.card ≤ 2*a
  have h : (Z.card:ℝ) * r^(2*a) ≤ (1+r)^s.card := by
    rw [← subsetSum,← nsmul_eq_mul,← sum_const]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (filter_subset (fun t => t.card ≤ 2*a) s.powerset)
      (fun _ _ _ => by unfold r;positivity))
    exact sum_le_sum fun t ht => pow_le_pow_of_le_one (by unfold r;norm_num)
      (by unfold r;norm_num) (mem_filter.mp ht).2
  apply le_of_mul_le_mul_right _ (by unfold r;norm_num : 0 < r^(2*a))
  apply h.trans
  rw [hs,pow_mul,pow_mul r,← mul_pow]
  exact pow_le_pow_left₀ (by unfold r;norm_num) (by unfold r;norm_num) _

theorem shrink {a n : ℕ} (ha : 0 < a) (hn : 0 < n) (half : 5*a ≤ 3*n) :
    (2^40:ℝ)^a * ((a:ℝ)/n)^(95*a) * n^2 ≤ 1 := by
  let r := (a:ℝ)/n
  have rp : 0 < r := by unfold r;positivity
  have hr : r ≤ 3/5 := by
    rw [show r = (a:ℝ)/n by rfl,div_le_div_iff₀ (by positivity) (by norm_num)]
    exact_mod_cast (show a*5 ≤ 3*n by omega)
  have aux : (a:ℝ) ≤ 2^a := by
    have h := one_add_mul_le_pow (by norm_num : (-2:ℝ) ≤ 1) a
    rw [show (1:ℝ)+1 = 2 by norm_num] at h
    linarith
  have h : r^(95*a) * (n:ℝ)^2 ≤ ((3/5:ℝ)^93)^a * (4:ℝ)^a := by
    rw [show 95*a = 93*a + (2*a-2) + 2 by omega,pow_add,mul_assoc,← mul_pow,
      show r * n = (a:ℝ) from div_mul_cancel₀ _ (by positivity)]
    apply mul_le_mul _ _ (by positivity) (by positivity)
    · rw [← pow_mul]
      exact (pow_le_pow_of_le_one rp.le (hr.trans (by norm_num)) (Nat.le_add_right _ _)).trans
        (pow_le_pow_left₀ rp.le hr _)
    · rw [show (4:ℝ) = 2^2 by norm_num,← pow_mul,mul_comm,pow_mul]
      exact pow_le_pow_left₀ (by positivity) aux _
  rw [mul_assoc]
  apply (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (2^40:ℝ)^a)).trans
  rw [← mul_pow,← mul_pow]
  exact pow_le_one₀ (by positivity) (by norm_num)

theorem chargeSides {a b n : ℕ} (ha : 0 < a) (hn : 0 < n)
    (hb : 10*b ≤ 11*a) (half : 5*a ≤ 3*n) :
    (2^16:ℝ)^a * (((b:ℝ)/n)^(98*a) * 4^a) ≤
      ((a:ℝ)/n)^a * ((a:ℝ)/n)^b * (1/((n:ℝ)^2 * (4^a * 4^a))) := by
  let r := (a:ℝ)/n
  have rp : 0 < r := by unfold r; positivity
  have le : (b:ℝ)/n ≤ (11/10)*r := by
    unfold r
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith [show 10*(b:ℝ) ≤ 11*a by exact_mod_cast hb]
  have hr : r ≤ 1 := (div_le_one (by positivity : (0:ℝ) < n)).mpr (by exact_mod_cast (show a ≤ n by omega))
  have g : ((b:ℝ)/n)^(98*a) ≤ ((2:ℝ)^14)^a * (r^(95*a) * (r^a * r^b)) := by
    apply (pow_le_pow_left₀ (by positivity) le _).trans
    rw [mul_pow]
    apply mul_le_mul _ _ (by positivity) (by positivity)
    · rw [pow_mul];exact pow_le_pow_left₀ (by positivity) (by norm_num) _
    · rw [← pow_add,← pow_add]
      exact pow_le_pow_of_le_one rp.le hr (by omega)
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right g (by positivity))
    (by positivity : (0:ℝ) ≤ (2^16:ℝ)^a)).trans
  rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
  have h : (2^16:ℝ)^a * (2^14)^a * 4^a * (4^a * 4^a) ≤ (2^40:ℝ)^a := by
    simp only [← mul_pow]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) a
  have k := (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h (pow_nonneg rp.le (95*a))) (sq_nonneg (n:ℝ))).trans
      (shrink ha hn half)
  calc
    _ = ((2^16:ℝ)^a * (2^14)^a * 4^a * (4^a * 4^a) * r^(95*a) * n^2) * (r^a * r^b) := by ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) k

theorem sidesSum [Fintype I] [Nonempty I] (a : ℕ) :
    (∑ Z ∈ ((univ : Finset I).powerset ×ˢ (univ : Finset I).powerset),
      ((a:ℝ)/Fintype.card I)^Z.1.card * ((a:ℝ)/Fintype.card I)^Z.2.card *
        (1/((Fintype.card I:ℝ)^2 * (4^a * 4^a)))) ≤ 1/(Fintype.card I:ℝ)^2 := by
  let n := Fintype.card I
  let r := (a:ℝ)/n
  have h : (1+r)^n ≤ 4^a := by
    apply (pow_le_pow_left₀ (by unfold r; positivity)
      (show 1+r ≤ exp r by linarith [add_one_le_exp r]) n).trans
    rw [← exp_nat_mul,show (n:ℝ)*r = a from mul_div_cancel₀ _ (by unfold n;positivity)]
    exact expFour _
  rw [← sum_mul,sum_product]
  simp only [← mul_sum,← sum_mul,subsetSum,card_univ]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul h h (by unfold r;positivity) (by positivity))
    (by positivity : (0:ℝ) ≤ 1/((Fintype.card I:ℝ)^2 * (4^a * 4^a)))).trans
  exact le_of_eq (by field_simp)
end Base
end Gap
