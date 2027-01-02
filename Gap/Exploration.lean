module
public import Gap.Frontier
@[expose] public section
noncomputable section
namespace Gap
open Finset
open scoped Classical
namespace Base
variable {V E F : Type} (B : Base V E)

def tilt (l : ℕ) (n : ℕ) := (2:ℝ)^(l/12) * (2/n)
def penalty (l : ℕ) := ((2:ℝ)^(l/12+204))⁻¹

def mass (l n : ℕ) (S : Finset (V × F)) (R : Trace E F) :=
  (tilt l n)^R.card * (penalty l)^((B.ends R \ S).card)

theorem positive (l n : ℕ) (S : Finset (V × F)) (R : Trace E F) : 0 ≤ B.mass l n S R := by
  unfold mass tilt penalty; positivity

def feeAt (l n : ℕ) (S : Finset (V × F)) (t : Port V E F) (u : F) :=
  if B.point t u ∈ S then tilt l n else tilt l n * penalty l * 2^200

theorem bill [Fintype F] (l : ℕ) (hl : 10000 ≤ l) (size : Fintype.card F = 2^l)
    (S : Finset (V × F)) (capS : cap S) (t : Port V E F) :
    ∑ u, B.feeAt l (Fintype.card F) S t u ≤ 1/2 := by
  let A := univ.filter fun u => B.point t u ∈ S
  have hA : A.card ≤ (S.filter fun v => v.1 = B.side t).card := by
    apply card_le_card_of_injOn (B.point t)
    · exact fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).2,rfl⟩
    · exact fun _ _ _ _ h => (Prod.mk.inj h).2
  have h : A.card * 2^(l/12+3) ≤ Fintype.card F := by
    apply (pow_le_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) (by decide : 10 ≠ 0)).mp
    rw [mul_pow]
    apply (Nat.mul_le_mul_right _ ((Nat.pow_le_pow_left hA 10).trans (capS _))).trans
    rw [size,← pow_mul,← pow_mul,← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hp : (0:ℝ) < Fintype.card F := by rw [size]; positivity
  have h1 : (A.card:ℝ) * tilt l (Fintype.card F) ≤ 1/4 := by
    have b : (A.card:ℝ) * 2^(l/12+3) ≤ Fintype.card F := by exact_mod_cast h
    rw [pow_add] at b
    unfold tilt
    field_simp
    linarith only [b]
  have h2 : (Fintype.card F:ℝ) * (tilt l (Fintype.card F)*penalty l*2^200) ≤ 1/4 := by
    unfold tilt penalty
    rw [pow_add]
    field_simp
    norm_num
  have le (u : F) : B.feeAt l (Fintype.card F) S t u ≤
      (if B.point t u ∈ S then tilt l (Fintype.card F) else 0) +
      tilt l (Fintype.card F)*penalty l*2^200 := by
    unfold feeAt
    split
    · exact le_add_of_nonneg_right (by unfold tilt penalty;positivity)
    · simp
  apply (sum_le_sum (fun i _ => le i)).trans
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,card_univ,nsmul_eq_mul,nsmul_eq_mul]
  exact (add_le_add h1 h2).trans (by norm_num)

theorem monoCap [Fintype F] {S A : Finset (V × F)} (h : S ⊆ A) (a : cap A) : cap S :=
  fun v => (Nat.pow_le_pow_left (card_le_card (filter_subset_filter _ h)) 10).trans (a v)

variable [Fintype E] [Fintype F] {B} {S : Finset (V × F)} {T : Finset (Port V E F)}
  {R : Trace E F} {t : Port V E F} {u : F} {l n : ℕ}

omit [Fintype E] [Fintype F] in
theorem transfer (val : B.valid S T) (ht : t ∈ T) (hi : B.trial t u ∈ R) (l n : ℕ) :
    B.mass l n S R =
    (if B.point t u ∈ S then tilt l n else tilt l n * penalty l) *
      B.mass l n (insert (B.point t u) S) (R.erase (B.trial t u)) := by
  have eq := remainder val ht hi rfl
  have add (A D : Finset (V × F)) : (A ∪ D).card = A.card + (D \ A).card := by
    have hx : A ∪ D = A ∪ (D \ A) := by ext; simp
    rw [hx,card_union_of_disjoint disjoint_sdiff_self_right]
  have a := add S (B.ends R)
  have b := add (insert (B.point t u) S) (B.ends (R.erase (B.trial t u)))
  rw [eq] at a
  unfold mass
  conv_lhs => rw [← card_erase_add_one hi,pow_succ]
  split
  · rename_i h
    rw [insert_eq_of_mem h] at a b ⊢
    rw [show (B.ends R \ S).card = (B.ends (R.erase (B.trial t u)) \ S).card by omega]
    ring
  · rename_i h
    rw [card_insert_of_notMem h] at b
    rw [show (B.ends R \ S).card =
      (B.ends (R.erase (B.trial t u)) \ insert (B.point t u) S).card + 1 by omega,pow_succ]
    ring

omit [Fintype F] in
theorem branchCost (ok : B.Admissible) (S : Finset (V × F)) (T : Finset (Port V E F))
    (t : Port V E F) (u : F) (l n : ℕ) :
    (if B.point t u ∈ S then tilt l n else tilt l n * penalty l) *
    2^(T ∪ B.extra S (B.point t u)).card ≤ B.feeAt l n S t u * 2^T.card := by
  unfold extra feeAt
  split
  · simp
  rw [mul_assoc _ ((2:ℝ)^200),← pow_add]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num)
    ((card_union_le _ _).trans (by have := B.portCard ok (B.point t u);omega)))
    (by unfold tilt penalty;positivity)

def ready (B : Base V E) (S : Finset (V × F)) (T : Finset (Port V E F))
    (n : ℕ) (R : Trace E F) :=
  B.Scan S T R ∧ cap (S ∪ B.ends R) ∧ T.card + 201*R.card ≤ n

theorem explore (ok : B.Admissible) (hl : 10000 ≤ l) (size : Fintype.card F = 2^l)
    (n : ℕ) (val : B.valid S T) (capS : cap S)
    (Q : Finset (Trace E F)) (h : ∀ R ∈ Q, B.ready S T n R) :
    ∑ R ∈ Q, B.mass l (Fintype.card F) S R ≤ 2^T.card := by
  induction n generalizing S T Q with
  | zero =>
    have sub : Q ⊆ {∅} := by
      intro R hr
      have := (h _ hr).2.2
      exact mem_singleton.mpr (card_eq_zero.mp (by omega))
    apply (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => B.positive _ _ _ _)).trans
    simp [mass,ends,one_le_pow₀]
  | succ n ih =>
    rcases eq_empty_or_nonempty T with rfl|⟨t,ht⟩
    · have sub : Q ⊆ {∅} := fun R hr => mem_singleton.mpr (h _ hr).1.done
      apply (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => B.positive _ _ _ _)).trans
      simp [mass,ends]
    let P := fun R : Trace E F => ∃ i ∈ R, B.active t i
    rw [← sum_filter_add_sum_filter_not Q P]
    have skip : ∑ R ∈ Q.filter (fun R => ¬ P R), B.mass l (Fintype.card F) S R ≤
        2^(T.erase t).card := by
      apply ih (fun s hs => val s (mem_erase.mp hs).2) capS
      intro R hr
      obtain ⟨hq,hn⟩ := mem_filter.mp hr
      obtain ⟨scan,cap',k⟩ := h _ hq
      exact ⟨scan.skip hn,cap',by have := card_erase_add_one ht;omega⟩
    have take : ∑ R ∈ Q.filter P, B.mass l (Fintype.card F) S R ≤
        ∑ u, B.feeAt l (Fintype.card F) S t u * 2^T.card := by
      apply sumCover _ _ (B.positive _ _ _) univ (fun u R => B.trial t u ∈ R)
      · intro R hr
        obtain ⟨i,hi,ha⟩ := (mem_filter.mp hr).2
        obtain ⟨u,rfl⟩ := B.trialAll ok t i ha
        exact ⟨u,mem_univ _,hi⟩
      intro u _
      let i := B.trial t u
      let W := @Finset.filter (Trace E F) (fun R => i ∈ R) (fun _ => Classical.propDecidable _) (Q.filter P)
      have memW (R : Trace E F) (hr : R ∈ W) : R ∈ Q.filter P ∧ i ∈ R := by
        exact (@mem_filter _ (fun R : Trace E F => i ∈ R) (fun _ => Classical.propDecidable _) _ _).mp hr
      let v := B.point t u
      let U := insert v S
      let Z := T ∪ B.extra S v
      let f := fun R : Trace E F => R.erase i
      let c := if v ∈ S then tilt l (Fintype.card F) else tilt l (Fintype.card F)*penalty l
      have props (R) (hr : R ∈ W) :
          B.ready U Z n (f R) ∧ B.mass l (Fintype.card F) S R = c * B.mass l (Fintype.card F) U (f R) := by
        obtain ⟨hq,hi⟩ := memW _ hr
        obtain ⟨a,b,k⟩ := h _ (mem_filter.mp hq).1
        have eq := remainder val ht hi (show B.trial t u = i from rfl)
        rw [eq] at b
        refine ⟨⟨a.take val ht rfl,b,?_⟩,transfer val ht hi l _⟩
        have small : (B.extra S v).card ≤ 200 := by
          unfold extra;split
          · simp
          · exact B.portCard ok _
        have e : Z.card ≤ T.card + 200 := (card_union_le _ _).trans (Nat.add_le_add_left small _)
        have r : (f R).card+1 = R.card := card_erase_add_one hi
        omega
      have inj : Set.InjOn f ↑W := by
        intro R hr Q hq eq
        have b := congrArg (insert i) eq
        unfold f at b
        rwa [insert_erase (memW _ hr).2,insert_erase (memW _ hq).2] at b
      apply le_trans _ (branchCost ok S T t u l _)
      change ∑ R ∈ W, B.mass l (Fintype.card F) S R ≤ c * 2^Z.card
      rw [sum_congr (s₂ := W) rfl (fun R hr => (props R hr).2),← mul_sum,← sum_image inj]
      apply mul_le_mul_of_nonneg_left _ (by unfold c tilt penalty;split <;> positivity)
      by_cases non : W.Nonempty
      · obtain ⟨R,hr⟩ := non
        apply ih (nextValid val v) (monoCap subset_union_left (props R hr).1.2.1)
        intro q hq
        obtain ⟨R,hr,rfl⟩ := mem_image.mp hq
        exact (props R hr).1
      · rw [not_nonempty_iff_eq_empty.mp non,image_empty,sum_empty];positivity
    rw [← sum_mul] at take
    have le := (add_le_add take skip).trans (add_le_add
      (mul_le_mul_of_nonneg_right (B.bill l hl size S capS t) (by positivity)) le_rfl)
    apply le.trans
    rw [← card_erase_add_one ht,pow_succ]
    linarith
end Base
end Gap
