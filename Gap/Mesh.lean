module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Sort
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Gap.Expansion
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section
noncomputable section
namespace Gap
open Finset
open scoped Classical

variable {T U Ω : Type} [Fintype T] [Fintype U] [Fintype Ω]
theorem bit_nonneg (P : Prop) : 0 ≤ bit P := by
  unfold bit; split <;> norm_num

theorem bit_le_one (P : Prop) : bit P ≤ 1 := by
  unfold bit; split <;> norm_num

theorem bit_mono {P Q : Prop} (h : P → Q) : bit P ≤ bit Q := by
  unfold bit; by_cases hp : P
  · simp [hp, h hp]
  · simp [hp]; split <;> norm_num

theorem bit_or_le (P Q : Prop) : bit (P ∨ Q) ≤ bit P + bit Q := by
  unfold bit; by_cases hp : P <;> by_cases hq : Q <;> simp [hp, hq]

theorem bit_not (P : Prop) : bit (¬ P) = 1 - bit P := by
  unfold bit; by_cases hp : P <;> simp [hp]

theorem bit_and_le_left (P Q : Prop) : bit (P ∧ Q) ≤ bit P :=
  bit_mono fun h => h.1

theorem bit_and_le_right (P Q : Prop) : bit (P ∧ Q) ≤ bit Q :=
  bit_mono fun h => h.2

namespace Law
variable (p : Law T)

def prob (p : Law T) (P : T → Prop) : ℝ := p.avg fun x => bit (P x)

theorem prob_nonneg (P : T → Prop) : 0 ≤ p.prob P :=
  p.lower fun _ => bit_nonneg _

theorem prob_le_one (P : T → Prop) : p.prob P ≤ 1 :=
  p.upper fun _ => bit_le_one _

theorem prob_mono {P Q : T → Prop} (h : ∀ x, P x → Q x) : p.prob P ≤ p.prob Q :=
  p.mono fun x => bit_mono (h x)

theorem prob_or_le (P Q : T → Prop) :
    p.prob (fun x => P x ∨ Q x) ≤ p.prob P + p.prob Q := by
  calc p.prob (fun x => P x ∨ Q x)
      ≤ p.avg (fun x => bit (P x) + bit (Q x)) := p.mono fun x => bit_or_le _ _
    _ = p.prob P + p.prob Q := by simp [prob, avg, mul_add, sum_add_distrib]

theorem prob_not (P : T → Prop) : p.prob (fun x => ¬ P x) = 1 - p.prob P := by
  simp only [prob, bit_not, avg, mul_sub, mul_one, sum_sub_distrib, p.total]

def map (φ : T → U) : Law U where
  w y := ∑ x ∈ univ.filter (fun x => φ x = y), p.w x
  pos y := sum_nonneg fun x _ => p.pos x
  total := by
    have h := Finset.sum_fiberwise_of_maps_to (s := (univ : Finset T)) (t := (univ : Finset U))
      (g := φ) (f := p.w) (fun _ _ => mem_univ _)
    exact h.trans p.total

@[simp] theorem map_avg (φ : T → U) (h : U → ℝ) :
    (p.map φ).avg h = p.avg (fun x => h (φ x)) := by
  simp only [avg, map, sum_mul]
  have hf := Finset.sum_fiberwise_of_maps_to (s := (univ : Finset T)) (t := (univ : Finset U))
    (g := φ) (f := fun x => p.w x * h (φ x)) (fun _ _ => mem_univ _)
  rw [← hf]
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro x hx
  rw [(mem_filter.mp hx).2]

def prod (q : Law U) : Law (T × U) where
  w xy := p.w xy.1 * q.w xy.2
  pos xy := mul_nonneg (p.pos xy.1) (q.pos xy.2)
  total := by
    rw [Fintype.sum_prod_type]
    simp_rw [← mul_sum, q.total, mul_one]
    exact p.total

@[simp] theorem prod_avg (q : Law U) (h : T × U → ℝ) :
    (p.prod q).avg h = p.avg fun x => q.avg fun y => h (x, y) := by
  simp only [avg, prod, Fintype.sum_prod_type, mul_sum, mul_assoc]

theorem uniform_avg [Nonempty T] (f : T → ℝ) :
    (uniform T).avg f = (∑ x : T, f x) / Fintype.card T := by
  simp only [avg, uniform, one_div, inv_mul_eq_div, ← sum_div]

theorem uniform_prob [Nonempty T] (P : T → Prop) :
    (uniform T).prob P = ((univ.filter P).card : ℝ) / Fintype.card T := by
  rw [prob, uniform_avg]
  congr 1
  simp only [bit, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]

end Law

/-! ### Finite-breakpoint partitions of an interval `[a, b]` -/

/-- A finite strictly increasing partition of `[a, b]` refining a finite set of breakpoints `pts`. -/
structure IntervalMesh (a b : ℝ) (pts : Finset ℝ) where
  n : ℕ
  hn : 0 < n
  pt : Fin (n + 1) → ℝ
  strictMono : StrictMono pt
  left_eq : pt 0 = a
  right_eq : pt ⟨n, Nat.lt_succ_self n⟩ = b
  refines : ∀ x ∈ pts, a < x → x < b → ∃ k : Fin (n + 1), pt k = x

namespace IntervalMesh

/-- Construct an `IntervalMesh` for any `a < b` and finite set `pts`. -/
def build (a b : ℝ) (hab : a < b) (pts : Finset ℝ) : IntervalMesh a b pts := by
  let S : Finset ℝ := (pts.filter fun x => a < x ∧ x < b) ∪ {a, b}
  have haS : a ∈ S := mem_union_right _ (by simp)
  have hbS : b ∈ S := mem_union_right _ (by simp)
  have hcard : 2 ≤ S.card := by
    have hsub : ({a, b} : Finset ℝ) ⊆ S := subset_union_right
    have hpair : ({a, b} : Finset ℝ).card = 2 := card_pair hab.ne
    exact hpair ▸ card_le_card hsub
  let e : Fin S.card ≃o S := S.orderIsoOfFin rfl
  let pt : Fin S.card → ℝ := fun k => (e k).1
  have hsm : StrictMono pt := fun i j hij => e.strictMono hij
  have hmin : pt ⟨0, by omega⟩ = a := by
    have hle : a ≤ pt ⟨0, by omega⟩ := by
      have hm := (e ⟨0, by omega⟩).2
      change a ≤ (e ⟨0, by omega⟩).1
      rcases mem_union.mp hm with h1 | h2
      · exact (mem_filter.mp h1).2.1.le
      · rcases mem_insert.mp h2 with h3 | h3
        · exact h3.ge
        · rw [mem_singleton.mp h3]; exact hab.le
    obtain ⟨k, hk⟩ := e.surjective ⟨a, haS⟩
    have hk0 : (⟨0, by omega⟩ : Fin S.card) ≤ k := Nat.zero_le k.1
    have hge : pt ⟨0, by omega⟩ ≤ a := by
      have := hsm.monotone hk0
      simpa [pt, hk] using this
    exact le_antisymm hge hle
  have hmax : pt ⟨S.card - 1, by omega⟩ = b := by
    have hge : pt ⟨S.card - 1, by omega⟩ ≤ b := by
      have hm := (e ⟨S.card - 1, by omega⟩).2
      change (e ⟨S.card - 1, by omega⟩).1 ≤ b
      rcases mem_union.mp hm with h1 | h2
      · exact (mem_filter.mp h1).2.2.le
      · rcases mem_insert.mp h2 with h3 | h3
        · rw [h3]; exact hab.le
        · rw [mem_singleton.mp h3]
    obtain ⟨k, hk⟩ := e.surjective ⟨b, hbS⟩
    have hkle : k ≤ ⟨S.card - 1, by omega⟩ := by
      change k.1 ≤ S.card - 1; omega
    have hle : b ≤ pt ⟨S.card - 1, by omega⟩ := by
      have := hsm.monotone hkle
      simpa [pt, hk] using this
    exact le_antisymm hge hle
  refine
    { n := S.card - 1
      hn := by omega
      pt := fun k => pt ⟨k.1, by omega⟩
      strictMono := fun i j hij => hsm hij
      left_eq := hmin
      right_eq := hmax
      refines := fun x hx hax hxb => ?_ }
  have hxS : x ∈ S := mem_union_left _ (mem_filter.mpr ⟨hx, hax, hxb⟩)
  obtain ⟨k, hk⟩ := e.surjective ⟨x, hxS⟩
  exact ⟨⟨k.1, by omega⟩, by simpa [pt] using congrArg Subtype.val hk⟩

variable {a b : ℝ} {pts : Finset ℝ} (M : IntervalMesh a b pts)

def lo (i : Fin M.n) : ℝ := M.pt i.castSucc
def hi (i : Fin M.n) : ℝ := M.pt i.succ
def midPt (i : Fin M.n) : ℝ := (M.lo i + M.hi i) / 2

theorem lo_lt_hi (i : Fin M.n) : M.lo i < M.hi i :=
  M.strictMono (show i.castSucc < i.succ from Nat.lt_succ_self i.1)

theorem a_le_lo (i : Fin M.n) : a ≤ M.lo i :=
  calc a = M.pt 0 := M.left_eq.symm
    _ ≤ M.lo i := M.strictMono.monotone (Nat.zero_le _)

theorem hi_le_b (i : Fin M.n) : M.hi i ≤ b :=
  calc M.hi i ≤ M.pt ⟨M.n, Nat.lt_succ_self M.n⟩ :=
        M.strictMono.monotone (Nat.lt_succ_iff.mp i.succ.isLt)
    _ = b := M.right_eq

theorem lo_lt_midPt (i : Fin M.n) : M.lo i < M.midPt i := by
  unfold midPt; linarith [M.lo_lt_hi i]

theorem midPt_lt_hi (i : Fin M.n) : M.midPt i < M.hi i := by
  unfold midPt; linarith [M.lo_lt_hi i]

/-- No breakpoint from `pts` lies strictly inside `(lo i, hi i)`. -/
theorem no_pt_inside {x : ℝ} (hx : x ∈ pts) (i : Fin M.n) :
    x ≤ M.lo i ∨ M.hi i ≤ x := by
  by_cases hax : a < x
  · by_cases hxb : x < b
    · obtain ⟨k, rfl⟩ := M.refines x hx hax hxb
      rcases le_or_gt k i.castSucc with h | h
      · exact Or.inl (M.strictMono.monotone h)
      · exact Or.inr (M.strictMono.monotone (Nat.succ_le_of_lt h))
    · push Not at hxb
      exact Or.inr ((M.hi_le_b i).trans hxb)
  · push Not at hax
    exact Or.inl (hax.trans (M.a_le_lo i))

theorem sum_telescope (f : ℝ → ℝ) :
    ∑ i : Fin M.n, (f (M.hi i) - f (M.lo i)) = f b - f a := by
  have aux : ∀ m (hm : m ≤ M.n),
      ∑ i : Fin m, (f (M.pt ⟨i.1 + 1, by omega⟩) - f (M.pt ⟨i.1, by omega⟩)) =
        f (M.pt ⟨m, by omega⟩) - f (M.pt 0) := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (by omega)]
      ring
  have h0 := aux M.n le_rfl
  rw [M.right_eq, M.left_eq] at h0
  exact h0

/-- Exact telescopic sum of subinterval lengths inside `[u, v]`. -/
theorem sum_subinterval_le (f : ℝ → ℝ) (hf : Monotone f) {u v : ℝ} (huv : u ≤ v)
    (P : Fin M.n → Prop) (hP : ∀ i, P i → u ≤ M.lo i ∧ M.hi i ≤ v) :
    ∑ i : Fin M.n, (if P i then f (M.hi i) - f (M.lo i) else 0) ≤ f v - f u := by
  have aux : ∀ m (hm : m ≤ M.n),
      ∑ i : Fin m, (if P ⟨i.1, by omega⟩ then
          f (M.pt ⟨i.1 + 1, by omega⟩) - f (M.pt ⟨i.1, by omega⟩) else 0) ≤
        f (max u (min v (M.pt ⟨m, by omega⟩))) - f (max u (min v (M.pt 0))) := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      rw [Fin.sum_univ_castSucc]
      have hrec := ih (by omega)
      simp only [Fin.val_castSucc, Fin.val_last]
      set i : Fin M.n := ⟨m, by omega⟩
      have hlo : M.pt ⟨m, by omega⟩ = M.lo i := rfl
      have hhi : M.pt ⟨m + 1, by omega⟩ = M.hi i := rfl
      rw [hlo] at hrec
      rw [hlo, hhi]
      by_cases hp : P i
      · simp only [hp, ite_true]
        obtain ⟨hu, hv⟩ := hP i hp
        have h1 : max u (min v (M.lo i)) = M.lo i := by
          rw [min_eq_right ((M.lo_lt_hi i).le.trans hv), max_eq_right hu]
        have h2 : max u (min v (M.hi i)) = M.hi i := by
          rw [min_eq_right hv, max_eq_right (hu.trans (M.lo_lt_hi i).le)]
        rw [h1] at hrec
        rw [h2]
        linarith
      · simp only [hp, ite_false, add_zero]
        have hmono : max u (min v (M.lo i)) ≤ max u (min v (M.hi i)) :=
          max_le_max_left u (min_le_min_left v (M.lo_lt_hi i).le)
        linarith [hf hmono]
  have htot := aux M.n le_rfl
  have h1 : max u (min v (M.pt ⟨M.n, Nat.lt_succ_self M.n⟩)) ≤ v :=
    max_le huv (min_le_left _ _)
  have h2 : u ≤ max u (min v (M.pt 0)) := le_max_left _ _
  have h3 := hf h1
  have h4 := hf h2
  calc ∑ i : Fin M.n, (if P i then f (M.hi i) - f (M.lo i) else 0)
      ≤ f (max u (min v (M.pt ⟨M.n, Nat.lt_succ_self M.n⟩))) -
          f (max u (min v (M.pt 0))) := htot
    _ ≤ f v - f u := by linarith

/-- Uniform distribution on `[a, b]` represented on `Fin M.n`. -/
def uniformLaw (hab : a < b) : Law (Fin M.n) where
  w i := (M.hi i - M.lo i) / (b - a)
  pos i := div_nonneg (sub_nonneg.mpr (M.lo_lt_hi i).le) (sub_nonneg.mpr hab.le)
  total := by
    rw [← sum_div, M.sum_telescope (fun x => x), div_self (sub_ne_zero.mpr hab.ne')]

theorem uniformLaw_prob_between (hab : a < b) {u v : ℝ} (huv : u ≤ v)
    (hu : u ∈ pts) (hv : v ∈ pts) :
    (M.uniformLaw hab).prob (fun i => u < M.midPt i ∧ M.midPt i < v) ≤ (v - u) / (b - a) := by
  rw [Law.prob, Law.avg]
  have hstep : ∀ i : Fin M.n,
      (M.uniformLaw hab).w i * bit (u < M.midPt i ∧ M.midPt i < v) =
        (if u ≤ M.lo i ∧ M.hi i ≤ v then M.hi i - M.lo i else 0) / (b - a) := by
    intro i
    have hiff : (u < M.midPt i ∧ M.midPt i < v) ↔ (u ≤ M.lo i ∧ M.hi i ≤ v) := by
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨?_, ?_⟩
        · rcases M.no_pt_inside hu i with h | h
          · exact h
          · linarith [M.midPt_lt_hi i]
        · rcases M.no_pt_inside hv i with h | h
          · linarith [M.lo_lt_midPt i]
          · exact h
      · rintro ⟨h1, h2⟩
        exact ⟨lt_of_le_of_lt h1 (M.lo_lt_midPt i), lt_of_lt_of_le (M.midPt_lt_hi i) h2⟩
    unfold bit uniformLaw
    simp only [hiff]
    split <;> ring
  simp_rw [hstep, ← sum_div]
  have hle := M.sum_subinterval_le (fun x => x) monotone_id huv
    (fun i => u ≤ M.lo i ∧ M.hi i ≤ v) fun _ h => h
  apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr hab.le)
  calc ∑ i : Fin M.n, (if u ≤ M.lo i ∧ M.hi i ≤ v then M.hi i - M.lo i else 0)
      = ∑ i : Fin M.n, (@ite ℝ (u ≤ M.lo i ∧ M.hi i ≤ v) (Classical.propDecidable _) (M.hi i - M.lo i) 0) := by
          apply sum_congr rfl; intro i _; by_cases h : u ≤ M.lo i ∧ M.hi i ≤ v <;> simp [h]
    _ ≤ v - u := hle

/-- Log-uniform distribution with density `1 / (u ln(b/a))` on `[a, b]` (`0 < a < b`). -/
def logUniformLaw (ha : 0 < a) (hab : a < b) : Law (Fin M.n) where
  w i := (Real.log (M.hi i) - Real.log (M.lo i)) / Real.log (b / a)
  pos i := by
    have hlo : 0 < M.lo i := lt_of_lt_of_le ha (M.a_le_lo i)
    have h1 : Real.log (M.lo i) ≤ Real.log (M.hi i) := Real.log_le_log hlo (M.lo_lt_hi i).le
    have h2 : 0 < Real.log (b / a) := Real.log_pos ((one_lt_div ha).mpr hab)
    exact div_nonneg (sub_nonneg.mpr h1) h2.le
  total := by
    have h2 : 0 < Real.log (b / a) := Real.log_pos ((one_lt_div ha).mpr hab)
    rw [← sum_div, M.sum_telescope Real.log, ← Real.log_div (ha.trans hab).ne' ha.ne',
      div_self h2.ne']

theorem logUniformLaw_lo_mul_w_le (ha : 0 < a) (hab : a < b) (i : Fin M.n) :
    (M.logUniformLaw ha hab).w i * M.lo i ≤ (M.hi i - M.lo i) / Real.log (b / a) := by
  have hlo : 0 < M.lo i := lt_of_lt_of_le ha (M.a_le_lo i)
  have hhi : 0 < M.hi i := hlo.trans (M.lo_lt_hi i)
  have h2 : 0 < Real.log (b / a) := Real.log_pos ((one_lt_div ha).mpr hab)
  unfold logUniformLaw
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ h2.le
  rw [← Real.log_div hhi.ne' hlo.ne']
  have hlog := Real.log_le_sub_one_of_pos (div_pos hhi hlo)
  have hmul := mul_le_mul_of_nonneg_right hlog hlo.le
  have heq : (M.hi i / M.lo i - 1) * M.lo i = M.hi i - M.lo i := by field_simp [hlo.ne']
  linarith

theorem logUniformLaw_avg_lo_le (ha : 0 < a) (hab : a < b) :
    (M.logUniformLaw ha hab).avg M.lo ≤ (b - a) / Real.log (b / a) := by
  unfold Law.avg
  calc ∑ i : Fin M.n, (M.logUniformLaw ha hab).w i * M.lo i
      ≤ ∑ i : Fin M.n, (M.hi i - M.lo i) / Real.log (b / a) :=
        sum_le_sum fun i _ => M.logUniformLaw_lo_mul_w_le ha hab i
    _ = (b - a) / Real.log (b / a) := by rw [← sum_div, M.sum_telescope (fun x => x)]


end IntervalMesh
namespace Round
def F (x : ℝ) : ℝ :=
  1 + Real.logb 2 (2 + x) / Real.logb 2 (2 + Real.logb 2 (2 + x))

theorem logb_two_ge_one {y : ℝ} (hy : 2 ≤ y) : 1 ≤ Real.logb 2 y := by
  have h1 : Real.logb 2 2 ≤ Real.logb 2 y :=
    Real.logb_le_logb_of_le (by norm_num) (by norm_num) hy
  simpa [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using h1

theorem F_ge_one {x : ℝ} (hx : 0 ≤ x) : 1 ≤ F x := by
  unfold F
  have hu : 1 ≤ Real.logb 2 (2 + x) := logb_two_ge_one (by linarith)
  have hd : 1 ≤ Real.logb 2 (2 + Real.logb 2 (2 + x)) := logb_two_ge_one (by linarith)
  have hdiv : 0 ≤ Real.logb 2 (2 + x) / Real.logb 2 (2 + Real.logb 2 (2 + x)) :=
    div_nonneg (by linarith) (by linarith)
  linarith

theorem F_pos {x : ℝ} (hx : 0 ≤ x) : 0 < F x :=
  lt_of_lt_of_le zero_lt_one (F_ge_one hx)

end Round
end Gap
