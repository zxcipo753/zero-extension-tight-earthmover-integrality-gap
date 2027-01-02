module
public import Gap.Budgets

@[expose] public section
noncomputable section
namespace Gap
open Finset Real
open scoped Classical
namespace Budget

theorem ratio {c x y z L : ℝ} (hc : 0 < c) (coef : c*(2*K^2*priceCoeff) ≤ fee/101)
    (hl : 0 ≤ L) (hx : 0 ≤ x) (size : x*z ≤ 2*K^2*L)
    (hy : 0 < y) (cost : y ≤ priceCoeff*z) {I : ℝ} (lb : L*fee/101 ≤ I) :
    c*x ≤ I/y := by
  apply (le_div_iff₀ hy).mpr
  apply (mul_le_mul_of_nonneg_left cost (mul_nonneg hc.le hx)).trans
  have hp : 0 < priceCoeff := by norm_num [priceCoeff,q]
  linarith only [mul_le_mul_of_nonneg_left size (mul_pos hc hp).le,
    mul_le_mul_of_nonneg_right coef hl,lb]

theorem witnesses : ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, 4 ≤ k → ∀ R : ℝ, 1 ≤ R →
    ∃ A : Problem, joint c k R A := by
  obtain ⟨N,b⟩ := exists_nat_gt (max (exp 1) (1+100*q))
  obtain ⟨hn,hn'⟩ := max_lt_iff.mp b
  have ln : 1 ≤ log N := by simpa using (log_lt_log (exp_pos _) hn).le
  have ng : (2:ℝ) ≤ N := by linarith [show 4 ≤ q by norm_num [q]]
  let H := max (K^2*N) (64*N*log N)
  have kp : 0 < K := by linarith [big]
  have hp : 0 < H := lt_of_lt_of_le (by positivity : 0 < K^2*N) (le_max_left _ _)
  have pp : 0 < priceCoeff := by norm_num [priceCoeff,q]
  let c := min (1/H) ((fee/101)/(2*K^2*priceCoeff))
  have hc : 0 < c := lt_min (by positivity) (by have := feePos; positivity)
  have coef : c*(2*K^2*priceCoeff) ≤ fee/101 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine ⟨c,hc,?_⟩
  intro k hk R hR
  let m := min (rateTwo k) R
  rcases le_total m H with sm|large
  · refine ⟨_,boundedCase hk hR hc ?_⟩
    exact (mul_le_mul_of_nonneg_left sm hc.le).trans
      ((le_div_iff₀ hp).mp (min_le_left _ _))
  obtain ⟨l,nl,env,cap,mb⟩ := select N (by exact_mod_cast ng) ln hk m (min_le_left _ _) large
  have nl' : (N:ℝ) ≤ l := by exact_mod_cast nl
  have ok : 1+100*q ≤ (l:ℝ) := by linarith
  obtain ⟨z,hz,hcap,room,ez⟩ := depth hR (by linarith : 1 ≤ (l:ℝ))
    (cap.trans (min_le_right _ _)) m mb
  let G := exampleAt l ok
  let D := G.asTower ok
  obtain ⟨t⟩ := G.nt
  have card : Fintype.card D.T ≤ k := by
    have e := D.envelope.trans env
    by_contra! lt
    exact e.not_gt (log_lt_log (by positivity) (by exact_mod_cast lt))
  let U := Fin (k - Fintype.card D.T)
  let B := (D.instanceOf.pad t U).raised (sq_nonneg z)
  obtain ⟨hp',ph,eh,ih⟩ := G.costs ok t U hz hcap
  have hpB : 0 < B.P := hp'
  have heB := hpB.trans_le B.order.1
  refine ⟨B.problem,⟨?_,paddingAspect G ok t U hz hcap room⟩,?_⟩
  · change Fintype.card (D.T ⊕ U) = k
    rw [Fintype.card_sum,Fintype.card_fin,Nat.add_sub_of_le card]
  obtain ⟨i,e,p⟩ := B.optima
  rw [i,e,p]
  have rg := (rateFacts hk).1
  have le : √R ≤ R := by nlinarith [Real.sq_sqrt (by linarith : 0 ≤ R)]
  have eq : min m (√R) = min (rateTwo k) (√R) := by
    rw [show m = min (rateTwo k) R from rfl,min_assoc,min_eq_right le]
  rw [eq] at ez
  exact ⟨hpB,heB,ratio hc coef (by positivity) (le_min rg.le (sqrt_nonneg _)) ez heB eh ih,
    ratio hc coef (by positivity) (le_min rg.le (by linarith)) (by rw [mul_one];exact mb)
      hpB (ph.trans (by norm_num [priceCoeff,q] : q+1001 ≤ priceCoeff*1)) ih⟩
end Budget

def earthRatios (k : ℕ) (R : ℝ) :=
  {v : ℝ | ∃ A : Problem, admissible k R A ∧ 0 < A.E ∧ A.I/A.E = v}

def metricRatios (k : ℕ) (R : ℝ) :=
  {v : ℝ | ∃ A : Problem, admissible k R A ∧ 0 < A.P ∧ A.I/A.P = v}

def gammaE (k : ℕ) (R : ℝ) := sSup (earthRatios k R)
def gammaP (k : ℕ) (R : ℝ) := sSup (metricRatios k R)

/-- Theorem 8. The same graph supplies both lower bounds. Each supremum
ranges over its own positive denominator, with arbitrary nonnegative costs. -/
theorem aspect :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ k : ℕ, 4 ≤ k → ∀ R : ℝ, 1 ≤ R →
      (∃ A : Problem, joint c k R A) ∧
      c * min (rateTwo k) (√R) ≤ gammaE k R ∧ gammaE k R ≤ C * min (rateTwo k) (√R) ∧
      c * min (rateTwo k) R ≤ gammaP k R ∧ gammaP k R ≤ C * min (rateTwo k) R := by
  obtain ⟨c,hc,w⟩ := Budget.witnesses
  refine ⟨c,1728,hc,by norm_num,?_⟩
  intro k hk R hr
  obtain ⟨A,a⟩ := w k hk R hr
  have e : A.I/A.E ∈ earthRatios k R := ⟨A,a.1,a.2.2.1,rfl⟩
  have p : A.I/A.P ∈ metricRatios k R := ⟨A,a.1,a.2.1,rfl⟩
  have ue : ∀ x ∈ earthRatios k R, x ≤ 1728*min (rateTwo k) (√R) := by
    rintro _ ⟨B,b,h,rfl⟩
    exact (upperRates hk hr B b).1 h
  have up : ∀ x ∈ metricRatios k R, x ≤ 1728*min (rateTwo k) R := by
    rintro _ ⟨B,b,h,rfl⟩
    exact (upperRates hk hr B b).2 h
  exact ⟨⟨A,a⟩,a.2.2.2.1.trans (le_csSup ⟨_,fun _ => ue _⟩ e),csSup_le ⟨_,e⟩ ue,
    a.2.2.2.2.trans (le_csSup ⟨_,fun _ => up _⟩ p),csSup_le ⟨_,p⟩ up⟩
end Gap
