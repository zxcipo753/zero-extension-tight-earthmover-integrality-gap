module
public import Gap.Tower
public import Gap.Growth
public import Gap.Projection

@[expose] public section
noncomputable section
namespace Gap
open Real Finset
open scoped Classical

theorem heightExists (l : ℕ) : ∃ n : ℕ, (l : ℝ) ≤ q^n := by
  obtain ⟨n,h⟩ := pow_unbounded_of_one_lt (l : ℝ) (by norm_num [q] : 1 < q)
  exact ⟨n,h.le⟩

def height (l : ℕ) := Nat.find (heightExists l)
theorem heightLower (l : ℕ) : (l : ℝ) ≤ q^height l := Nat.find_spec (heightExists l)

theorem heightUpper {l : ℕ} (hl : 4 ≤ (l : ℝ)) :
    (height l : ℝ) + 1 ≤ 3 * log l := by
  have h4 : 1 ≤ log l := by
    have h := log_le_log (by norm_num) hl
    rw [show (4:ℝ) = 2*2 by norm_num,log_mul (by norm_num) (by norm_num)] at h
    linarith [log_two_gt_d9]
  cases he : height l with
  | zero => simp; linarith
  | succ k =>
    have h : q^k < (l:ℝ) := lt_of_not_ge
      (Nat.find_min (heightExists l) (show k < height l by omega))
    have a := log_lt_log (pow_pos qPos k) h
    rw [log_pow] at a
    have b : 1 ≤ log q := by
      have t := log_le_log (by norm_num : (0:ℝ) < 2*2) (by norm_num [q] : 2*2 ≤ q)
      rw [log_mul (by norm_num) (by norm_num)] at t
      linarith [log_two_gt_d9]
    rw [Nat.cast_succ]
    nlinarith

def enlargement (l : ℕ) := (2:ℝ)^l * (1 + 100*q)

theorem logEnvelope {k l : ℕ} (hk : 0 < (k:ℝ)) (hl : 4 ≤ (l:ℝ))
    (hq : 1 + 100*q ≤ (l : ℝ))
    (bound : (k:ℝ) ≤ 2 * 2^l * (enlargement l)^(height l+1)) :
    log k ≤ 8*l*log l := by
  have log2 := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  have logL : 1 ≤ log l := by
    have h := log_le_log (by norm_num) hl
    rw [show (4:ℝ) = 2*2 by norm_num,log_mul (by norm_num) (by norm_num)] at h
    linarith [log_two_gt_d9]
  have qp : 0 < 1+100*q := by norm_num [q]
  have ep : 0 < enlargement l := by unfold enlargement; positivity
  have split : log (enlargement l) ≤ 2*l := by
    rw [enlargement,log_mul (by positivity) qp.ne',log_pow]
    nlinarith [log_le_sub_one_of_pos qp]
  have b := log_le_log hk bound
  rw [log_mul (by positivity) (by positivity),log_mul (by norm_num) (by positivity),
    log_pow,log_pow,Nat.cast_succ] at b
  have t := mul_le_mul_of_nonneg_left split (by positivity : (0:ℝ) ≤ height l + 1)
  nlinarith [mul_le_mul_of_nonneg_right (heightUpper hl) (by positivity : (0:ℝ) ≤ 2*l)]

variable {X Y Z F T : Type} [Fintype X] [Fintype T] [Fintype F] [Nonempty F]

/-- The ordinary subdivision introduces steps minus one new vertices per old edge. -/
theorem subdivisionCount {v w m l : ℕ} (edges : m ≤ 100*v)
    (count : w = (v + (steps-1)*m) * 2^l) : (w:ℝ) ≤ v * enlargement l := by
  have h : v + (steps-1)*m ≤ v + steps*(100*v) :=
    Nat.add_le_add_left (Nat.mul_le_mul (Nat.sub_le _ _) edges) _
  rw [count,Nat.cast_mul,enlargement]
  apply (mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr h) (by positivity)).trans
  push_cast
  rw [stepsQ]
  exact le_of_eq (by ring)

namespace Matching
omit [Nonempty F] in
theorem distanceCap (σ : Copies → Equiv.Perm F) {l : ℕ} (size : Fintype.card F = 2^l)
    (d : Distance (F ⊕ F)) (paths : unitMetric d (fun x y => ∃ i, move σ (some i) x = y))
    (x : F ⊕ F) : (univ.filter fun y => d.D x y ≤ l/16).card ≤ Fintype.card F := by
  apply ballCap σ size d.D _ x
  intro u v k h
  obtain ⟨m,hm,he⟩ := paths u v
  rw [he,le_div_iff₀ (by norm_num : (0:ℝ) < 16)] at h
  have le : m ≤ k/16 := Nat.le_div_iff_mul_le (by decide) |>.mpr (by exact_mod_cast h)
  have mono : Monotone (ball σ u) := monotone_nat_of_le_succ (fun _ => grows σ _)
  apply mono le
  clear le he h
  induction hm with
  | here => simp [ball]
  | extend _ h ih =>
    obtain ⟨i,rfl⟩ := h
    exact stay σ _ (some i) ih
end Matching

end Gap
