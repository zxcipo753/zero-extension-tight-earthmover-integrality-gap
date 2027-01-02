module
public import Gap.Rates
public import Gap.Costs
public import Gap.Applications

@[expose] public section
noncomputable section
namespace Gap
open Finset Real
open scoped Classical
namespace Budget

def K := diamCoeff+4
theorem big : 64 ≤ K := by norm_num [K,diamCoeff,q]

variable {k l : ℕ} {R z : ℝ}

theorem select (N : ℕ) (hn : 2 ≤ N) (hn' : 1 ≤ log N)
    (hk : 4 ≤ k) (m : ℝ) (mg : m ≤ rateTwo k)
    (large : max (K^2*N) (64*N*log N) ≤ m) :
    ∃ l : ℕ, N ≤ l ∧ 8*l*log l ≤ log k ∧ K^2*l ≤ m ∧ m ≤ 2*K^2*l := by
  have bn := big
  have kp : 0 < K := by linarith
  have np : (2:ℝ) ≤ N := by exact_mod_cast hn
  obtain ⟨lm,lg⟩ := max_le_iff.mp large
  have hi := (rateFacts hk).2.1
  have hlog : 1 < log k := by
    nlinarith [mul_le_mul_of_nonneg_left hn' (by positivity : (0:ℝ) ≤ N)]
  obtain ⟨u,nu,en,rate⟩ := chooseScale 8 N (by norm_num) hn hn' k (by linarith)
  let l := ⌊m/K^2⌋₊
  have mp : 0 ≤ m := le_trans (by positivity) lm
  have lt : (l:ℝ) ≤ m/K^2 := Nat.floor_le (by positivity)
  have a : K^2*l ≤ m := (le_div_iff₀' (by positivity)).mp lt
  have low : N ≤ l := Nat.le_floor ((le_div_iff₀' (by positivity)).mpr lm)
  have high : m ≤ 2*K^2*l := by
    have e := (div_lt_iff₀ (by positivity : 0 < K^2)).mp (Nat.lt_floor_add_one (m/K^2))
    change m < ((l:ℝ)+1)*K^2 at e
    have t : (1:ℝ) ≤ l := by exact_mod_cast (show 1 ≤ l by omega)
    linarith [mul_le_mul_of_nonneg_left t (sq_nonneg K)]
  have le : (l:ℝ) ≤ u := by
    have e := baseChange k hlog
    linarith [mul_le_mul_of_nonneg_right (show 64 ≤ K^2 by nlinarith)
      (Nat.cast_nonneg l : (0:ℝ) ≤ l)]
  have ll : (N:ℝ) ≤ l := by exact_mod_cast low
  have lp : 0 < (l:ℝ) := by linarith
  have lg' : 1 ≤ log l := hn'.trans (log_le_log (by linarith) ll)
  refine ⟨l,low,?_,a,high⟩
  apply le_trans _ en
  apply mul_le_mul (by linarith) (log_le_log lp le) (by linarith) (by positivity)

theorem depth (hr : 1 ≤ R) (hl : 1 ≤ (l:ℝ)) (cap : K^2*l ≤ R)
    (m : ℝ) (mb : m ≤ 2*K^2*l) :
    ∃ z : ℝ, 1 ≤ z ∧ z^2 ≤ l ∧ K^2*l^2 ≤ z^2*R ∧
      min m (√R)*z ≤ 2*K^2*l := by
  have kp : 0 < K := by linarith [big]
  have hs : 0 < √R := by positivity
  let y := K*l/√R
  have sq : y^2*R = K^2*l^2 := by
    unfold y
    rw [div_pow,mul_pow,Real.sq_sqrt (by linarith),div_mul_cancel₀ _ (by linarith)]
  refine ⟨max 1 y,le_max_left _ _,?_,?_,?_⟩
  · rcases max_choice 1 y with e|e <;> rw [e]
    · simpa using hl
    · apply le_of_mul_le_mul_right _ (by linarith : 0 < R)
      rw [sq]
      linarith [mul_le_mul_of_nonneg_right cap (Nat.cast_nonneg l : (0:ℝ) ≤ l)]
  · rw [← sq]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by unfold y; positivity)
      (le_max_right _ _) _) (by linarith)
  · rcases max_choice 1 y with e|e <;> rw [e]
    · rw [mul_one]; exact (min_le_left _ _).trans mb
    · apply (mul_le_mul_of_nonneg_right (min_le_right _ _) (by unfold y; positivity : 0 ≤ y)).trans
      unfold y
      rw [mul_div_cancel₀ _ hs.ne']
      exact mul_le_mul_of_nonneg_right (by nlinarith [big]) (by positivity)

theorem paddingAspect (G : Geometry l) (large : 1+100*q ≤ (l:ℝ)) (t : G.T)
    (U : Type) [Fintype U] (hz : 1 ≤ z) (cap : z^2 ≤ (l:ℝ)) (room : K^2*l^2 ≤ z^2*R) :
    Aspect ((((G.asTower large).instanceOf.pad t U).raised (sq_nonneg z)).d) R := by
  let B := (G.asTower large).instanceOf
  have hl : 1 ≤ (l:ℝ) := by linarith [qPos]
  refine ⟨z^2,by positivity,?_,?_⟩
  · intro x y ne
    rw [Instance.raisedD,surcharge,ite_eq_right ne]
    exact le_add_of_nonneg_left (Distance.pos _ _ _)
  intro x y
  have stem (u : G.T ⊕ U) : Instance.stem u ≤ 1 := by cases u <;> simp [Instance.stem]
  have h := G.diameter large (Instance.collapse t x) (Instance.collapse t y)
  rw [G.scale] at h
  have d : (B.pad t U).d.D x y ≤ diamCoeff*l^2+2 := by
    change (B.leaves t U).D x y ≤ _
    by_cases eq : x = y
    · rw [eq,Distance.refl]; unfold diamCoeff q; positivity
    · simp only [Instance.leaves,ite_eq_right eq]
      change _ + G.O.d.D _ _ + _ ≤ _
      linarith! [stem x,stem y]
  rw [Instance.raisedD,surcharge]
  have b : diamCoeff*l^2+2+z^2 ≤ K^2*l^2 := by
    have q1 : K ≤ K^2 := by nlinarith [big]
    have u := mul_le_mul_of_nonneg_right q1 (sq_nonneg (l:ℝ))
    unfold K at u ⊢
    nlinarith
  apply le_trans _ (b.trans room)
  exact add_le_add d (by split <;> linarith [sq_nonneg z])
end Budget
end Gap
