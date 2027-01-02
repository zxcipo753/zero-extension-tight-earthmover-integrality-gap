module
public import Gap.Expansion
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section
noncomputable section
namespace Gap
open Finset
open scoped Classical


variable {I Ω : Type} [Fintype Ω]

def avoid (p : Law Ω) (bad : I → Ω → Prop) (s : Finset I) :=
  p.avg fun w => bit (∀ i ∈ s, ¬ bad i w)

theorem chain (A : Finset I → ℝ) (x : I → ℝ) (hx : ∀ i, x i < 1) (n : ℕ)
    (ih : ∀ s : Finset I, s.card < n → ∀ i ∉ s, (1 - x i)*A s ≤ A (insert i s))
    (s t : Finset I) (hd : Disjoint s t) (hc : (s ∪ t).card ≤ n) :
    A s * ∏ i ∈ t, (1 - x i) ≤ A (s ∪ t) := by
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi rec =>
    rw [union_insert] at hc ⊢
    have hnot : i ∉ s ∪ t := by
      simp only [mem_union,not_or]
      exact ⟨fun h => disjoint_left.mp hd h (mem_insert_self _ _),hi⟩
    rw [card_insert_of_notMem hnot] at hc
    rw [prod_insert hi,mul_left_comm]
    exact (mul_le_mul_of_nonneg_left (rec (hd.mono_right (subset_insert _ _)) (by omega))
      (sub_nonneg.mpr (hx i).le)).trans (ih _ (by omega) _ hnot)

theorem quotient (A : Finset I → ℝ) (ha : ∀ s, 0 ≤ A s)
    (N : I → Finset I) (p x : I → ℝ) (hx : ∀ i, 0 ≤ x i ∧ x i < 1)
    (lop : ∀ i s, i ∉ s → Disjoint s (N i) → A s - A (insert i s) ≤ p i * A s)
    (mon : ∀ i s t, s ⊆ t → A t - A (insert i t) ≤ A s - A (insert i s))
    (crit : ∀ i s, s ⊆ N i → p i ≤ x i * ∏ j ∈ s, (1 - x j))
    (s : Finset I) (i : I) (hi : i ∉ s) : (1 - x i)*A s ≤ A (insert i s) := by
  induction hn : s.card using Nat.strong_induction_on generalizing s i with
  | h n ih =>
    let t := s \ N i
    let u := s ∩ N i
    have td : t ⊆ s := sdiff_subset
    have eq : t ∪ u = s := by ext; simp [t,u]; tauto
    have dis : Disjoint t u := disjoint_left.mpr (fun _ ht hu =>
      (mem_sdiff.mp ht).2 (mem_inter.mp hu).2)
    have bound := chain A x (fun j => (hx j).2) n
      (fun v hv j hj => ih _ hv v j hj rfl) t u dis (by rw [eq,hn])
    rw [eq] at bound
    have h1 := (mon i t s td).trans (lop i t (fun h => hi (td h)) sdiff_disjoint)
    have h2 := mul_le_mul_of_nonneg_right (crit i u inter_subset_right) (ha t)
    have h3 := mul_le_mul_of_nonneg_left bound (hx i).1
    linarith

theorem expFactor (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1/2) :
    Real.exp (-2*x) ≤ 1-x := by
  rw [neg_mul,Real.exp_neg,inv_eq_one_div,div_le_iff₀ (Real.exp_pos _)]
  nlinarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2*x))
    (show 0 ≤ 1-x by linarith)]

theorem productBound (x : I → ℝ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1/2) (s : Finset I) :
    Real.exp (-2 * ∑ i ∈ s, x i) ≤ ∏ i ∈ s, (1-x i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi,prod_insert hi,mul_add,Real.exp_add]
    exact mul_le_mul (expFactor _ (hx i).1 (hx i).2) ih (Real.exp_pos _).le
      (by linarith [(hx i).2])

theorem localLemma [Fintype I] (law : Law Ω) (bad : I → Ω → Prop)
    (N : I → Finset I) (p h : I → ℝ)
    (lop : ∀ i s, i ∉ s → Disjoint s (N i) →
      avoid law bad s - avoid law bad (insert i s) ≤ p i * avoid law bad s)
    (hx : ∀ i, 0 ≤ p i * Real.exp (h i / 1000) ∧ p i * Real.exp (h i / 1000) ≤ 1/2)
    (load : ∀ i, 2 * (∑ j ∈ N i, p j * Real.exp (h j / 1000)) ≤ h i/1000) :
    ∃ w, ∀ i, ¬ bad i w := by
  let A := avoid law bad
  let x := fun i => p i * Real.exp (h i/1000)
  have ha (s) : 0 ≤ A s := law.lower fun _ => (bitRange _).1
  have mon (i : I) (s t : Finset I) (hst : s ⊆ t) :
      A t - A (insert i t) ≤ A s - A (insert i s) := by
    unfold A avoid
    rw [← Law.sub,← Law.sub]
    apply law.mono
    intro w
    have imp : (∀ j ∈ t, ¬ bad j w) → (∀ j ∈ s, ¬ bad j w) := fun ht j hj => ht j (hst hj)
    simp only [forall_mem_insert,bit]
    by_cases hi : bad i w <;> by_cases ht : ∀ j ∈ t, ¬ bad j w <;>
      by_cases hs : ∀ j ∈ s, ¬ bad j w <;> simp [hi, ht, hs]
    all_goals grind
  have crit (i : I) (s : Finset I) (hs : s ⊆ N i) : p i ≤ x i * ∏ j ∈ s, (1-x j) := by
    have hh := sum_le_sum_of_subset_of_nonneg (f := x) hs (fun j _ _ => (hx j).1)
    have hl : 2*(∑ j ∈ N i,x j) ≤ h i/1000 := load i
    have he : Real.exp (-(h i/1000)) ≤ ∏ j ∈ s, (1-x j) :=
      (Real.exp_le_exp.mpr (by linarith)).trans (productBound x hx s)
    have eq : x i * Real.exp (-(h i/1000)) = p i := by
      unfold x; rw [mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one]
    exact eq.symm.trans_le (mul_le_mul_of_nonneg_left he (hx i).1)
  have pos (s : Finset I) : 0 < A s := by
    induction s using Finset.induction_on with
    | empty => simp [A,avoid,bit]
    | @insert i s hi ih =>
      have ht (j) : 0 ≤ x j ∧ x j < 1 := ⟨(hx j).1,lt_of_le_of_lt (hx j).2 (by norm_num)⟩
      exact lt_of_lt_of_le (mul_pos (sub_pos.mpr (ht i).2) ih)
        (quotient A ha N p x ht lop mon crit s i hi)
  by_contra! hn
  have hzero : A univ ≤ 0 := by
    apply law.upper
    intro w
    obtain ⟨i,hi⟩ := hn w
    rw [bit,ite_eq_right (fun h => h i (mem_univ i) hi)]
  exact (pos univ).not_ge hzero
end Gap
