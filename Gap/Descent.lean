module
public import Gap.Stop

@[expose] public section
noncomputable section
namespace Gap
open Finset
open scoped Classical


variable {T V E Ω : Type} [Fintype T] [Nonempty T] [Fintype V] [Fintype E] [Fintype Ω]
variable (d : Distance T) {s : ℝ} {n : ℕ} {u : Edge T}

/-- A tree supplied with the local geometric data at each subdivision. -/
inductive Built (d : Distance T) : ℕ → ℝ → Edge T → Prop
  | base (x y : T) {L : ℝ} (h : 0 < L) : Built d 0 L (leaf x y)
  | step {k : ℕ} {r : ℝ} {e : Edge T} {W I Z : Type} [Fintype W] [Fintype I] [Fintype Z]
      (S : Step T W I e) (hs : 0 < r) (P : SmallSets d W Z r) (Q : Balls d Z (a*r))
      (join : S.joined) (h : ∀ j < S.m, ∀ i, Built d k r ((S.row j).child i)) :
      Built d (k+1) (q*r) e

omit [Nonempty T] in
theorem Built.tree (h : Built d n s u) : Tree T n u := by
  induction h with
  | base x y _ => exact Tree.base x y
  | step S _ _ _ _ _ ih => exact Tree.step S ih

def Charge (s : ℝ) (u : Edge T) :=
  fee*s * (1 - loss d s u + 100 * expense d fee s u) ≤ 101 * u.cost d.D

theorem chargeCases (hs : 0 < s) (tr : Tree T n u)
    (next : u.cost d.D ≤ fee*s → a*s ≤ d.F u.law → fee*s ≤ 101 * u.cost d.D) :
    Charge d s u := by
  have hp := mul_pos feePos hs
  have hn := tr.positive d.pos
  unfold Charge loss expense bit
  split <;> split <;> first | linarith | exact (by linarith [next (by linarith) (by linarith)])

theorem Segment.aggregate (R : Segment T E) (h : ∀ i, Charge d s (R.child i)) :
    fee*s * (1 - R.rate (loss d s) + 100 * R.rate (expense d fee s)) ≤ 101 * R.load d.D := by
  unfold Charge at h
  have hh := R.p.mono h
  rw [Law.mul,Law.add,Law.sub,Law.const,Law.mul,Law.mul] at hh
  exact hh

/-- A one-step potential pays for the first expense even on a tie. -/
theorem Built.charge (h : Built d n s u) : Charge d s u := by
  induction h with
  | base x y hs =>
    apply chargeCases d hs (Tree.base x y)
    intro cheap wide
    have hf := (show fee < a by norm_num [fee,q,a])
    have ht := d.atCenter (leaf x y).law y
    change d.D x y ≤ _ at cheap
    simp only [Edge.law,leaf,Law.mid_avg,Law.atom_avg,d.refl] at ht wide
    linarith [mul_lt_mul_of_pos_right hf hs,mul_pos aPos hs]
  | @step k r e W I Z _ _ _ S hr P Q join sub ih =>
    have tr := fun j hj i => (sub j hj i).tree d
    apply chargeCases d (mul_pos (by norm_num [q]) hr) (Tree.step S tr)
    intro cheap wide
    have stop := S.stop d fee feePos le_rfl hr P Q join tr cheap wide
    have hh := sum_le_sum (s := range S.m) (fun j hj =>
      (S.row j).aggregate d (ih j (mem_range.mp hj)))
    rw [← mul_sum,sum_add_distrib,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,
      S.size,← mul_sum,← mul_sum,← S.split] at hh
    linarith only [hh,mul_le_mul_of_nonneg_left stop (mul_pos feePos hr).le]

theorem Segment.rootStop (R : Segment T E) (b : ℝ) (hb : 0 < b) (cap : b ≤ fee) (hs : 0 < s)
    (P : SmallSets d V Ω s) (Q : Balls d Ω (a*s))
    (B : Bundle V E) (ν : V → Law T) (hi : R.Internal B ν)
    (tr : ∀ i, Tree T n (R.child i)) (cheap : R.load d.D ≤ b*s)
    (wide : a*(q*s) ≤ d.F (B.v.bind ν)) :
    R.rate (loss d s) ≤ 100 * R.rate (expense d b s) := by
  have h1 := R.stopBundle d b hb cap hs P Q B ν hi tr
    (by have bd := cheap.trans (mul_le_mul_of_nonneg_right cap hs.le); unfold fee q a at bd; unfold a; linarith)
    (by unfold a q at wide; linarith)
  have h2 := R.ratePos (fun c => small d s c.right) (fun _ => (bitRange _).1)
  have h3 := R.ratePos (expense d b s) (fun _ => (bitRange _).1)
  linarith [(R.lossRate d (s := s)).1]

theorem Segment.rootBound (R : Segment T E) (hs : 0 < s)
    (P : SmallSets d V Ω s) (Q : Balls d Ω (a*s))
    (B : Bundle V E) (ν : V → Law T) (hi : R.Internal B ν)
    (tr : ∀ i, Built d n s (R.child i))
    (wide : a*(q*s) ≤ d.F (B.v.bind ν)) :
    fee*s ≤ 101 * R.load d.D := by
  have hp := mul_pos feePos hs
  by_cases cheap : R.load d.D ≤ fee*s
  · have h := R.rootStop d fee feePos le_rfl hs P Q B ν hi (fun i => (tr i).tree d) cheap wide
    linarith only [R.aggregate d (fun i => (tr i).charge d),mul_le_mul_of_nonneg_left h hp.le]
  · linarith

/-- The joint terminal experiment is indexed by X. -/
theorem rootSpread {X : Type} [Fintype X] (p : Law X) (t f : X → T)
    (hs : 0 < s)
    (sep : q*s/32 ≤ p.avg (fun x => p.avg fun y => d.D (t x) (t y)))
    (cheap : p.avg (fun x => d.D (t x) (f x)) < q*s/128) :
    a*(q*s) ≤ d.F (p.bind (fun x => Law.atom (f x))) := by
  obtain ⟨z,hz⟩ := d.center (p.bind (fun x => Law.atom (f x)))
  rw [hz]
  simp only [Law.bind_avg,Law.atom_avg]
  have h := p.mono fun x => p.mono (fun y => show d.D (t x) (t y) ≤
      d.D (t x) z + d.D (t y) z by rw [d.symm (t y) z]; exact d.tri _ _ _)
  simp only [Law.add,Law.const] at h
  have h' := p.mono fun x => d.tri (t x) (f x) z
  rw [Law.add] at h'
  unfold a q
  unfold q at sep cheap
  linarith
end Gap
