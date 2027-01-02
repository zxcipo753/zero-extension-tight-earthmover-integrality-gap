module
public import Gap.Bundle

@[expose] public section
noncomputable section
namespace Gap
open Finset
open scoped Classical


variable {T V E : Type} [Fintype T] [Fintype V] [Fintype E]

/-- The functional evaluates the sum over bottom labels, scaled by q to the depth. -/
structure Edge (T : Type) [Fintype T] where
  left : Law T
  right : Law T
  cost : (T → T → ℝ) → ℝ

def Edge.law (u : Edge T) := u.left.mid u.right
def leaf (x y : T) : Edge T := ⟨Law.atom x, Law.atom y, fun k => k x y⟩

structure Segment (T E : Type) [Fintype T] [Fintype E] where
  p : Law E
  child : E → Edge T

namespace Segment
variable (R : Segment T E)
def first := R.p.bind fun i => (R.child i).left
def last := R.p.bind fun i => (R.child i).right
def load (k : T → T → ℝ) := R.p.avg fun i => (R.child i).cost k

structure Internal (B : Bundle V E) (ν : V → Law T) : Prop where
  prob : R.p = B.e
  left : ∀ i, (R.child i).left = ν (B.l i)
  right : ∀ i, (R.child i).right = ν (B.r i)

theorem internalAvg {B : Bundle V E} {ν : V → Law T} (h : R.Internal B ν)
    (f : T → ℝ) :
    (B.v.bind ν).avg f = (R.first.avg f + R.last.avg f)/2 := by
  simp only [first,last,Law.bind_avg,h.left,h.right,h.prob]
  have hh := B.regular fun x => (ν x).avg f
  rw [Law.add] at hh
  linarith
end Segment

/-- The two end matchings can use the same index type as the internal bundles
by repeating their edges. Only the probability laws enter the estimates. -/
structure Step (T V E : Type) [Fintype T] [Fintype V] [Fintype E] (u : Edge T) where
  m : ℕ
  size : (m : ℝ) = q
  row : ℕ → Segment T E
  layer : ℕ → Law T
  start : layer 0 = u.left
  finish : layer m = u.right
  first : ∀ j < m, (row j).first = layer j
  last : ∀ j < m, (row j).last = layer (j+1)
  B : ℕ → Bundle V E
  ν : ℕ → V → Law T
  inside : ∀ j, 0 < j → j+1 < m → (row j).Internal (B j) (ν j)
  split : ∀ k, u.cost k = ∑ j ∈ range m, (row j).load k

inductive Tree (T : Type) [Fintype T] : ℕ → Edge T → Prop
  | base (x y : T) : Tree T 0 (leaf x y)
  | step {n : ℕ} {u : Edge T} {V E : Type} [Fintype V] [Fintype E]
      (S : Step T V E u) (h : ∀ j < S.m, ∀ i, Tree T n ((S.row j).child i)) :
      Tree T (n+1) u

variable {n : ℕ} {u : Edge T}

theorem Tree.positive (tr : Tree T n u) {k : T → T → ℝ} (hk : ∀ x y, 0 ≤ k x y) :
    0 ≤ u.cost k := by
  induction tr with
  | base x y => exact hk x y
  | step S _ ih =>
    rw [S.split]
    exact sum_nonneg fun j hj => (S.row j).p.lower (ih j (mem_range.mp hj))

theorem intervalVariation (f g : ℕ → ℝ) (m : ℕ)
    (h : ∀ j < m, |f j - f (j+1)| ≤ g j) (x y : ℕ) (hx : x ≤ m) (hy : y ≤ m) :
    |f x - f y| ≤ ∑ j ∈ range m, g j := by
  induction m generalizing x y with
  | zero => simp [show x = 0 by omega,show y = 0 by omega]
  | succ m ih =>
    rw [sum_range_succ]
    have hm := h m (by omega)
    have hp := (abs_nonneg _).trans hm
    have ih' := ih (fun j hj => h j (by omega))
    rcases Nat.eq_or_lt_of_le hx with rfl|hx <;> rcases Nat.eq_or_lt_of_le hy with rfl|hy
    · simpa using add_nonneg ((abs_nonneg _).trans (ih' m m le_rfl le_rfl)) hp
    · rw [abs_sub_comm] at hm
      exact (abs_sub_le _ (f m) _).trans (by linarith [ih' m y le_rfl (by omega)])
    · exact (abs_sub_le _ (f m) _).trans (add_le_add (ih' x m (by omega) le_rfl) hm)
    · exact (ih' x y (by omega) (by omega)).trans (le_add_of_nonneg_right hp)

namespace Step
variable (S : Step T V E u) (d : Distance T)
theorem along
    (h : ∀ j < S.m, ∀ i, let c := (S.row j).child i; d.test c.left c.right (c.cost d.D))
    (x y : ℕ) (hx : x ≤ S.m) (hy : y ≤ S.m) :
    d.test (S.layer x) (S.layer y) (u.cost d.D) := by
  intro f hf
  rw [S.split]
  apply intervalVariation (fun j => (S.layer j).avg f) (fun j => (S.row j).load d.D)
    S.m _ x y hx hy
  intro j hj
  rw [← S.first j hj,← S.last j hj]
  simp only [Segment.first,Segment.last,Law.bind_avg,← Law.sub]
  exact (Law.absAvg _ _).trans ((S.row j).p.mono fun i => h j hj i f hf)

theorem nearby
    (h : ∀ j < S.m, ∀ i, let c := (S.row j).child i; d.test c.left c.right (c.cost d.D))
    (j : ℕ) (hj : 0 < j) (hj' : j+1 < S.m) :
    d.test u.law ((S.B j).v.bind (S.ν j)) (u.cost d.D) := by
  intro f hf
  rw [Edge.law,Law.mid_avg,(S.row j).internalAvg (S.inside j hj hj'),
    S.first j (by omega),S.last j (by omega),← S.start,← S.finish]
  have x := abs_le.mp (S.along d h 0 j (by omega) (by omega) f hf)
  have y := abs_le.mp (S.along d h S.m (j+1) le_rfl (by omega) f hf)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem cheapest (k : T → T → ℝ) (hp : ∀ j < S.m, 0 ≤ (S.row j).load k) :
    ∃ j, 0 < j ∧ j+1 < S.m ∧ 116 * (S.row j).load k ≤ 2 * u.cost k := by
  have hm : 118 ≤ S.m := by
    have hh : (118 : ℝ) ≤ S.m := by rw [S.size]; norm_num [q]
    exact_mod_cast hh
  by_contra! hn
  let I := (range S.m).erase 0 |>.erase (S.m-1)
  have hi : I ⊆ range S.m := (erase_subset _ _).trans (erase_subset _ _)
  have hc : I.card = S.m - 2 := by
    unfold I
    rw [card_erase_of_mem (by simp; omega),card_erase_of_mem (by simp; omega),card_range]
    omega
  have hsum := sum_lt_sum_of_nonempty
    (show I.Nonempty from card_pos.mp (by rw [hc];omega))
    (f := fun _ => 2 * u.cost k) (g := fun j => 116 * (S.row j).load k)
    (fun j hj => by simp [I] at hj; exact hn j (by omega) (by omega))
  rw [sum_const,nsmul_eq_mul,← mul_sum] at hsum
  have he : (116 : ℝ) ≤ I.card := by exact_mod_cast (show 116 ≤ I.card by omega)
  have hl := sum_le_sum_of_subset_of_nonneg (f := fun j => (S.row j).load k) hi
    (fun j hj _ => hp j (mem_range.mp hj))
  rw [← S.split] at hl
  have hn' := (sum_nonneg (s := I) (fun j hj => hp j (mem_range.mp (hi hj)))).trans hl
  nlinarith
end Step

theorem Tree.transport (tr : Tree T n u) (d : Distance T) :
    d.test u.left u.right (u.cost d.D) := by
  induction tr with
  | base x y =>
    intro f hf
    simpa [leaf] using hf x y
  | step S _ ih =>
    simpa only [S.start,S.finish] using S.along d ih 0 S.m (Nat.zero_le _) le_rfl
end Gap
