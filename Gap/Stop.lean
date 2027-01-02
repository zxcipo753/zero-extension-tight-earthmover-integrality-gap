module
public import Gap.Spread

@[expose] public section
noncomputable section
namespace Gap
open Finset
open scoped Classical


variable {T V E Ω : Type} [Fintype T] [Nonempty T] [Fintype V] [Fintype E] [Fintype Ω]
variable (d : Distance T) {s : ℝ} {n : ℕ}

def loss (s : ℝ) (u : Edge T) := bit (d.F u.law < a*s)
def expense (b s : ℝ) (u : Edge T) := bit (b*s < u.cost d.D)
def small (s : ℝ) (p : Law T) := bit (d.F p ≤ 2*a*s)

theorem lossEnd (u : Edge T) :
    loss d s u ≤ small d s u.left ∧ loss d s u ≤ small d s u.right := by
  have := d.midLower u.left u.right
  have := d.Fpos u.left
  have := d.Fpos u.right
  unfold loss small Edge.law bit
  constructor <;> split <;> split <;> linarith

theorem crossing (b : ℝ) (hb : 0 < b) (cap : b ≤ fee) {u : Edge T} (tr : Tree T n u) (hs : 0 < s) (P : Balls d Ω (a*s)) :
    |small d s u.left - small d s u.right| ≤ expense d b s u := by
  have h1 := d.spreadDiff (tr.transport d)
  have h2 := d.spreadDiff (d.flip (tr.transport d))
  have h3 := d.midLower u.left u.right
  have h4 : d.F u.law - d.F u.left ≤ u.cost d.D/2 := by
    apply d.spreadDiff
    intro f hf
    rw [Edge.law,Law.mid_avg]
    have := abs_le.mp (tr.transport d f hf)
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have h5 : b*s < a*s := mul_lt_mul_of_pos_right (cap.trans_lt (by norm_num [fee,q,a])) hs
  by_cases h : b*s < u.cost d.D
  · have h6 : expense d b s u = 1 := ite_eq_left h
    rw [h6]
    unfold small bit
    split <;> split <;> norm_num
  have gap := tr.spread d hs P b hb cap (le_of_not_gt h)
  unfold Edge.law at gap h4
  unfold small expense bit
  rw [ite_eq_right h]
  split <;> split <;> norm_num
  all_goals rcases gap with g|g <;> linarith

namespace Segment
variable (R : Segment T E)

def rate (f : Edge T → ℝ) := R.p.avg fun i => f (R.child i)

theorem stopBundle (b : ℝ) (hb : 0 < b) (cap : b ≤ fee) (hs : 0 < s) (P : SmallSets d V Ω s) (Q : Balls d Ω (a*s))
    (B : Bundle V E) (ν : V → Law T) (hi : R.Internal B ν)
    (tr : ∀ i, Tree T n (R.child i)) (cheap : R.load d.D ≤ a*s/100)
    (wide : 4011*s < d.F (B.v.bind ν)) :
    R.rate (fun c => small d s c.left) + R.rate (fun c => small d s c.right) ≤
      100 * R.rate (expense d b s) := by
  have ht (i) : d.test (ν (B.l i)) (ν (B.r i)) ((R.child i).cost d.D) := by
    rw [← hi.left,← hi.right]
    exact (tr i).transport d
  rw [load,hi.prob] at cheap
  have many := B.bundle d ν _ hs P ht cheap wide
  let f := fun x => small d s (ν x)
  have half : B.v.avg f < 1/2 := by
    apply lt_of_le_of_lt _ many
    apply B.v.mono
    intro x
    unfold f small bit
    split <;> split <;> linarith [mul_pos aPos hs]
  have ex : min (B.v.avg f) (1 - B.v.avg f) ≤ 50 * B.boundary f :=
    B.expand fun x => d.F (ν x) ≤ 2*a*s
  rw [min_eq_left (by linarith)] at ex
  have he : B.boundary f ≤ R.rate (expense d b s) := by
    rw [rate,hi.prob]
    apply B.e.mono
    intro i
    unfold f
    rw [← hi.left,← hi.right]
    exact crossing d b hb cap (tr i) hs Q
  have reg := B.regular f
  rw [Law.add] at reg
  simp only [rate,hi.left,hi.right,hi.prob] at *
  unfold f at reg
  linarith

theorem lossRate :
    R.rate (loss d s) ≤ R.rate (fun c => small d s c.left) ∧
    R.rate (loss d s) ≤ R.rate (fun c => small d s c.right) :=
  ⟨R.p.mono fun i => (lossEnd d (R.child i)).1,R.p.mono fun i => (lossEnd d (R.child i)).2⟩

omit [Nonempty T] in
theorem ratePos (f : Edge T → ℝ) (hf : ∀ u, 0 ≤ f u) : 0 ≤ R.rate f :=
  R.p.lower fun i => hf (R.child i)
end Segment

variable {u : Edge T}
namespace Step
variable (S : Step T V E u)

def joined := ∀ j, j+1 < S.m → ∀ f : Law T → ℝ,
  (S.row j).rate (fun c => f c.right) = (S.row (j+1)).rate (fun c => f c.left)

omit [Nonempty T] in
theorem sumCharge (x y : ℕ → ℝ) (hy : ∀ j, 0 ≤ y j)
    (hi : ∀ j, 0 < j → j+1 < S.m → x j ≤ 100 * y j)
    (hf : x 0 + x 1 ≤ 100 * y 1)
    (hl : x (S.m-1) + x (S.m-2) ≤ 100 * y (S.m-2)) :
    ∑ j ∈ range S.m, x j ≤ 100 * ∑ j ∈ range S.m, y j := by
  have hm : 4 ≤ S.m := by
    have h : (4 : ℝ) ≤ S.m := by rw [S.size];norm_num [q]
    exact_mod_cast h
  have h (j) (hj : j ∈ range S.m) :
      x j ≤ 100*y j + (if j = 0 then x 0 else 0) -
        (if j = 1 then x 0 else 0) +
        (if j = S.m-1 then x (S.m-1) else 0) -
        (if j = S.m-2 then x (S.m-1) else 0) := by
    have := mem_range.mp hj
    split_ifs <;> first | omega | (subst j; linarith [hy 0,hy (S.m-1)]) |
      linarith [hi j (by omega) (by omega)]
  have hh := sum_le_sum h
  rw [sum_sub_distrib,sum_add_distrib,sum_sub_distrib,sum_add_distrib,← mul_sum,
    sum_ite_eq',sum_ite_eq',sum_ite_eq',sum_ite_eq',
    ite_eq_left (mem_range.mpr (by omega)),ite_eq_left (mem_range.mpr (by omega)),
    ite_eq_left (mem_range.mpr (by omega)),ite_eq_left (mem_range.mpr (by omega))] at hh
  linarith

theorem stop (b : ℝ) (hb : 0 < b) (cap : b ≤ fee) (hs : 0 < s) (P : SmallSets d V Ω s) (Q : Balls d Ω (a*s))
    (seam : S.joined) (tr : ∀ j < S.m, ∀ i, Tree T n ((S.row j).child i))
    (cheap : u.cost d.D ≤ b*(q*s)) (wide : a*(q*s) ≤ d.F u.law) :
    ∑ j ∈ range S.m, (S.row j).rate (loss d s) ≤
      100 * ∑ j ∈ range S.m, (S.row j).rate (expense d b s) := by
  have hm : 4 ≤ S.m := by
    have h : (4 : ℝ) ≤ S.m := by rw [S.size]; norm_num [q]
    exact_mod_cast h
  have budget := cheap.trans (mul_le_mul_of_nonneg_right cap (mul_pos (by norm_num [q]) hs).le)
  have ht := fun j hj i => (tr j hj i).transport d
  have inside (j : ℕ) (hj : 0 < j) (hj' : j+1 < S.m) :=
    (S.row j).stopBundle d b hb cap hs P Q _ _ (S.inside j hj hj') (tr j (by omega))
      (by
        have he : (S.row j).load d.D ≤ u.cost d.D := by
          rw [S.split]
          exact single_le_sum (fun k hk => (S.row k).p.lower
            (fun i => (tr k (mem_range.mp hk) i).positive d.pos)) (mem_range.mpr (by omega))
        unfold fee q a at budget
        unfold a
        linarith)
      (by
        have h := d.spreadDiff (S.nearby d ht j hj hj')
        unfold fee q a at budget
        unfold a q at wide
        linarith)
  have rp (j : ℕ) := (S.row j).ratePos (fun c => small d s c.right) (fun _ => (bitRange _).1)
  apply S.sumCharge (fun j => (S.row j).rate (loss d s)) (fun j => (S.row j).rate (expense d b s)) (fun j => (S.row j).ratePos (expense d b s) fun _ => (bitRange _).1)
  · intro j hj hj'
    linarith [inside j hj hj',rp j,((S.row j).lossRate (s := s) d).1]
  · linarith [inside 1 (by omega) (by omega),((S.row 1).lossRate (s := s) d).2,((S.row 0).lossRate (s := s) d).2,
      seam 0 (by omega) (small d s)]
  · have endlink := seam (S.m-2) (by omega) (small d s)
    rw [show S.m-2+1 = S.m-1 by omega] at endlink
    linarith [inside (S.m-2) (by omega) (by omega),((S.row (S.m-2)).lossRate (s := s) d).1,
      ((S.row (S.m-1)).lossRate (s := s) d).1]
end Step
end Gap
