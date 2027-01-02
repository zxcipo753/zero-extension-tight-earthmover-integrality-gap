module
public import Gap.Scalar

@[expose] public section
noncomputable section
namespace Gap
open Finset
open scoped Classical


variable {T Ω : Type} [Fintype T] [Fintype Ω] {n : ℕ} {u : Edge T}

def kernel (p : Law Ω) (f : Ω → T → T → ℝ) (x y : T) :=
  p.avg fun w => ∑ z, |f w z x - f w z y|

theorem Tree.compare (tr : Tree T n u) (p : Law Ω) (f : Ω → T → T → ℝ)
    (d : Distance T) (c : ℝ) (h : ∀ x y, kernel p f x y ≤ c * d.D x y) :
    p.avg (fun w => ∑ z, u.cost (line (f w z)).D) ≤ c * u.cost d.D := by
  induction tr with
  | base x y => exact h x y
  | step S _ ih =>
    simp only [S.split]
    rw [mul_sum]
    have sw (w : Ω) : (∑ z, ∑ j ∈ range S.m, (S.row j).load (line (f w z)).D) =
        ∑ j ∈ range S.m, ∑ z, (S.row j).load (line (f w z)).D := sum_comm
    simp only [sw]
    have av (a : ℕ → Ω → ℝ) : p.avg (fun w => ∑ j ∈ range S.m, a j w) =
        ∑ j ∈ range S.m, p.avg (a j) := by
      simp only [Law.avg,mul_sum]
      rw [sum_comm]
    rw [av (fun j w => ∑ z, (S.row j).load (line (f w z)).D)]
    apply sum_le_sum
    intro j hj
    simp only [Segment.load,← Law.sums]
    rw [Law.commute p,← Law.mul]
    exact (S.row j).p.mono (ih j (mem_range.mp hj))

theorem Tree.family (tr : Tree T n u) (p : Law Ω) (f : Ω → T → T → ℝ)
    (d : Distance T) (c : ℝ) (h : ∀ x y, kernel p f x y ≤ c * d.D x y) :
    u.law.avg (fun x => u.law.avg (kernel p f x)) ≤ 4 * (c * u.cost d.D) := by
  have hh := p.mono fun w => sum_le_sum (s := univ) (fun z _ => tr.scalar (f w z))
  simp only [← mul_sum,Law.mul] at hh
  refine le_trans ?_ (hh.trans (mul_le_mul_of_nonneg_left (tr.compare p f d c h) (by norm_num)))
  unfold kernel variation
  simp only [Law.sums]
  have sw (z : T) :
      u.law.avg (fun x => u.law.avg fun y => p.avg fun w => |f w z x - f w z y|) =
      p.avg (fun w => u.law.avg fun x => u.law.avg fun y => |f w z x - f w z y|) := by
    simp_rw [Law.commute u.law p]
  simp only [sw,le_refl]

theorem labelSum (x y : T) (b c : ℝ) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (∑ z : T, |(if x = z then b else 0) - (if y = z then c else 0)|) =
      if x = y then |b-c| else b+c := by
  by_cases e : x = y
  · subst y
    have each (z : T) : |(if x = z then b else 0) - (if x = z then c else 0)| =
        if x = z then |b-c| else 0 := by split <;> simp
    simp only [each]
    simp
  · have each (z : T) : |(if x = z then b else 0) - (if y = z then c else 0)| =
        (if x = z then b else 0) + (if y = z then c else 0) := by
      by_cases hx : x = z <;> by_cases hy : y = z
      · exact (e (hx.trans hy.symm)).elim
      all_goals simp [hx,hy,abs_of_nonneg hb,abs_of_nonneg hc]
    simp only [each,sum_add_distrib]
    simp [e]

theorem Tree.partition (tr : Tree T n u) (P : Partition T Ω)
    (d : Distance T) (c : ℝ) (h : ∀ x y, P.sep x y ≤ c * d.D x y) :
    u.law.avg (fun x => u.law.avg (P.sep x)) ≤ 4 * (c * u.cost d.D) := by
  let f := fun w z x => if P.part w x = z then (1 : ℝ) else 0
  have eq (x y : T) : kernel P.law f x y = 2 * P.sep x y := by
    unfold kernel f Partition.sep
    rw [← Law.mul]
    congr 1
    funext w
    rw [labelSum _ _ _ _ (by norm_num) (by norm_num)]
    unfold bit
    split <;> norm_num
    assumption
  have h1 := tr.family P.law f d (2*c) (fun x y => by rw [eq]; linarith [h x y])
  change u.law.avg (fun x => u.law.avg fun y => kernel P.law f x y) ≤ _ at h1
  simp only [eq,Law.mul] at h1
  linarith

/-- Only the restrictions of these partitions to each indicated ball matter. -/
structure Balls (d : Distance T) (Ω : Type) [Fintype Ω] (r : ℝ) where
  P : T → Partition T Ω
  diameter : ∀ z w x y, d.D x z ≤ 32*r → d.D y z ≤ 32*r →
    (P z).part w x = (P z).part w y → d.D x y ≤ r/4
  separate : ∀ z x y, d.D x z ≤ 32*r → d.D y z ≤ 32*r →
    r * (P z).sep x y ≤ 40960 * d.D x y

namespace Balls
variable {d : Distance T} {r : ℝ} (B : Balls d Ω r) (z : T)

def shade (r t : ℝ) := max 0 (min (16*r) (32*r-t))
def feature (w : Ω) (i x : T) :=
  if (B.P z).part w x = i then shade r (d.D x z) else 0

theorem shadeLip (b c : ℝ) : |shade r b - shade r c| ≤ |b-c| := by
  unfold shade
  have h := abs_le.mp (le_refl |b-c|)
  simp only [max_def,min_def]
  split_ifs <;> apply abs_le.mpr <;> constructor <;> linarith

theorem upper (hr : 0 < r) (x y : T) :
    kernel (B.P z).law (B.feature z) x y ≤ 1310721 * d.D x y := by
  let b := shade r (d.D x z)
  let c := shade r (d.D y z)
  have hb : 0 ≤ b := le_max_left _ _
  have hc : 0 ≤ c := le_max_left _ _
  have hbc : |b-c| ≤ d.D x y := (shadeLip _ _).trans (d.radial z x y)
  have hb' : b ≤ 16*r := max_le (by linarith) (min_le_left _ _)
  have hc' : c ≤ 16*r := max_le (by linarith) (min_le_left _ _)
  unfold kernel feature
  change (B.P z).law.avg (fun w => ∑ i, |(if (B.P z).part w x = i then b else 0) - (if (B.P z).part w y = i then c else 0)|) ≤ _
  simp only [labelSum _ _ _ _ hb hc]
  by_cases h : d.D x z ≤ 32*r ∧ d.D y z ≤ 32*r
  · have hh := (B.P z).law.mono (f := fun w =>
        if (B.P z).part w x = (B.P z).part w y then |b-c| else b+c)
        (g := fun w => d.D x y + 32*r * bit ((B.P z).part w x ≠ (B.P z).part w y))
        (fun w => by unfold bit; split <;> simp_all only [ne_eq,not_true_eq_false,
          ite_false,mul_zero,mul_one] <;> linarith [d.pos x y])
    rw [Law.add,Law.const,Law.mul] at hh
    have sep := B.separate z x y h.1 h.2
    unfold Partition.sep at sep
    linarith only [hh,sep]
  · have hz : b = 0 ∨ c = 0 := by
      by_cases hx : d.D x z ≤ 32*r
      · right
        have := not_le.mp (fun hy => h ⟨hx,hy⟩)
        exact max_eq_left ((min_le_right _ _).trans (by linarith))
      · left
        exact max_eq_left ((min_le_right _ _).trans (by linarith))
    apply Law.upper
    intro w
    change (if _ then |b-c| else b+c) ≤ _
    split <;> rcases hz with h|h <;> linarith [d.pos x y, abs_le.mp hbc]

theorem point (hr : 0 < r) (m : ℝ) (hm : m ≤ 4*r) (x y : T) :
    d.D x y ≤ r/4 + kernel (B.P z).law (B.feature z) x y +
      2 * (|d.D x z - m| + |d.D y z - m|) := by
  have ht := d.tri x z y
  rw [d.symm z y] at ht
  have hv := abs_nonneg (d.D x z - m)
  have hw := abs_nonneg (d.D y z - m)
  by_cases h : d.D x z ≤ 16*r ∧ d.D y z ≤ 16*r
  · have hh : d.D x y - r/4 ≤ kernel (B.P z).law (B.feature z) x y := by
      apply Law.lower
      intro w
      unfold feature
      have e (t : ℝ) (ht' : t ≤ 16*r) : shade r t = 16*r := by
        unfold shade
        rw [min_eq_left (by linarith),max_eq_right (by linarith)]
      simp only [e _ h.1,e _ h.2]
      rw [labelSum _ _ _ _ (by linarith) (by linarith)]
      split
      · rename_i eq
        linarith [B.diameter z w x y (by linarith) (by linarith) eq,abs_nonneg (16*r-16*r)]
      · linarith
    linarith
  · have hk : 0 ≤ kernel (B.P z).law (B.feature z) x y :=
      Law.lower _ fun _ => sum_nonneg fun _ _ => abs_nonneg _
    have h1 := le_abs_self (d.D x z - m)
    have h2 := le_abs_self (d.D y z - m)
    rcases lt_or_ge (16*r) (d.D x z) with hx|hx
    · linarith
    · have hy := not_le.mp (fun hy => h ⟨hx,hy⟩)
      linarith
end Balls

theorem Tree.spread [Nonempty T] (tr : Tree T n u) (d : Distance T)
    {s : ℝ} (hs : 0 < s) (B : Balls d Ω (a*s)) (b : ℝ) (_hb : 0 < b) (hb' : b ≤ fee) (cheap : u.cost d.D ≤ b*s) :
    d.F u.law < a*s ∨ 4*a*s < d.F u.law := by
  have budget := cheap.trans (mul_le_mul_of_nonneg_right hb' hs.le)
  by_contra! mid
  obtain ⟨z,hz⟩ := d.center u.law
  let h := fun x => d.D x z
  have hr := mul_pos aPos hs
  have dev := (deviation u.law h).trans (tr.scalar h)
  have lip : u.cost (line h).D ≤ u.cost d.D := by
    clear mid hz cheap dev budget
    induction tr with
    | base x y => exact d.radial z x y
    | step S _ ih =>
      rw [S.split,S.split]
      exact sum_le_sum fun j hj => (S.row j).p.mono (ih j (mem_range.mp hj))
  have ub := tr.family _ _ _ _ (B.upper z hr)
  change u.law.avg (fun x => u.law.avg fun y => kernel _ _ x y) ≤ _ at ub
  have pt := u.law.mono fun x => u.law.mono (B.point z hr (d.F u.law) (by linarith) x)
  simp only [Law.add,Law.const,Law.mul] at pt
  have lb := u.law.lower (d.atCenter u.law)
  have sw := u.law.commute u.law d.D
  unfold h at dev
  rw [← hz] at dev
  have strict : (a*s)/4 + 4*(1310721*(fee*s)) + 16*(fee*s) < a*s := by
    unfold fee a q
    linarith
  linarith only [mid.1,sw,lb,pt,ub,strict,dev,lip,budget]
end Gap
