module
public import Gap.Law

@[expose] public section
noncomputable section
namespace Gap
open Finset
open scoped Classical


variable {V E : Type} [Fintype V] [Fintype E]

def bit (P : Prop) : ℝ := if P then 1 else 0
theorem bitRange (P : Prop) : 0 ≤ bit P ∧ bit P ≤ 1 := by
  unfold bit; split <;> simp

def variation (p : Law V) (f : V → ℝ) :=
  p.avg fun x => p.avg fun y => |f x - f y|

structure Bundle (V E : Type) [Fintype V] [Fintype E] where
  v : Law V
  e : Law E
  l : E → V
  r : E → V
  regular : ∀ f, e.avg (fun i => f (l i) + f (r i)) = 2 * v.avg f
  expand : ∀ S : V → Prop,
    let b := fun x => bit (S x)
    min (v.avg b) (1 - v.avg b) ≤ 50 * e.avg (fun i => |b (l i) - b (r i)|)

namespace Bundle
variable (B : Bundle V E)

def boundary (f : V → ℝ) := B.e.avg fun i => |f (B.l i) - f (B.r i)|

theorem coarea (f : V → ℝ) (hf : ∀ x, 0 ≤ f x)
    (s : Finset ℝ) (hs : ∀ x, 0 < f x → f x ∈ s) :
    variation B.v f ≤ 100 * B.boundary f ∧
    (B.v.avg (fun x => bit (0 < f x)) ≤ 1/2 → B.v.avg f ≤ 50 * B.boundary f) := by
  induction hn : s.card using Nat.strong_induction_on generalizing s f with
  | h n ih =>
    by_cases hz : ∀ x, f x = 0
    · rw [show f = fun _ => 0 from funext hz]; simp [variation,boundary]
    let t := s.filter (0 < ·)
    have ht : t.Nonempty := by
      push Not at hz
      obtain ⟨x,hx⟩ := hz
      have h := lt_of_le_of_ne (hf x) (Ne.symm hx)
      exact ⟨_,mem_filter.mpr ⟨hs x h,h⟩⟩
    let c := t.min' ht
    have hc := mem_filter.mp (show c ∈ s.filter (0 < ·) from min'_mem t ht)
    let b := fun x => bit (0 < f x)
    let g := fun x => f x - c * b x
    have cases' (x) : (f x = 0 ∧ b x = 0 ∧ g x = 0) ∨
        (c ≤ f x ∧ b x = 1 ∧ g x = f x - c) := by
      by_cases hx : 0 < f x
      · right
        have hb : b x = 1 := ite_eq_left hx
        exact ⟨min'_le t _ (mem_filter.mpr ⟨hs x hx,hx⟩), hb, by simp [g,hb]⟩
      · have h := le_antisymm (le_of_not_gt hx) (hf x)
        exact Or.inl ⟨h, ite_eq_right hx, by simp [g,b,bit,h]⟩
    have hg (x) : 0 ≤ g x := by
      rcases cases' x with h|h <;> linarith
    have peel (x y) : |f x - f y| = |g x - g y| + c * |b x - b y| := by
      rcases cases' x with ⟨hx,hb,hg'⟩|⟨hx,hb,hg'⟩ <;>
        rcases cases' y with ⟨hy,hb',hg''⟩|⟨hy,hb',hg''⟩ <;>
        rw [hb,hb',hg',hg''] <;> simp only [sub_self, abs_zero, mul_zero, add_zero,
          zero_sub, abs_neg, abs_one, mul_one, sub_zero]
      all_goals try rw [abs_of_nonneg (by linarith : 0 ≤ f x - c)]
      all_goals try rw [abs_of_nonneg (by linarith : 0 ≤ f y - c)]
      all_goals try rw [hx]
      all_goals try rw [hy]
      all_goals simp only [zero_sub, sub_zero, abs_neg, abs_zero, sub_sub_sub_cancel_right]
      all_goals try rw [abs_of_nonneg (hf x)]
      all_goals try rw [abs_of_nonneg (hf y)]
      all_goals linarith
    have step := ih ((s.erase c).image fun z => z - c).card
      (by rw [← hn]; exact lt_of_le_of_lt card_image_le (card_erase_lt_of_mem hc.1))
      g hg ((s.erase c).image fun z => z - c) (by
      intro x hx
      rcases cases' x with h|h
      · linarith
      · exact mem_image.mpr ⟨f x,mem_erase.mpr ⟨by linarith,hs x (by linarith)⟩,h.2.2.symm⟩) rfl
    have be : B.boundary f = B.boundary g + c * B.boundary b := by
      unfold boundary
      simp only [peel,Law.add,Law.mul]
    have ve : variation B.v f = variation B.v g + c * variation B.v b := by
      unfold variation
      simp only [peel,Law.add,Law.mul]
    have ex : min (B.v.avg b) (1 - B.v.avg b) ≤ 50 * B.boundary b := B.expand _
    have cut : variation B.v b ≤ 2 * min (B.v.avg b) (1 - B.v.avg b) := by
      have one (u : V → ℝ) (hu : ∀ x, 0 ≤ u x) (he : ∀ x y, |b x-b y| ≤ u x + u y) :
          variation B.v b ≤ 2 * B.v.avg u := by
        have hh := B.v.mono fun x => B.v.mono (he x)
        simp only [Law.add,Law.const] at hh
        unfold variation
        linarith
      rcases le_total (B.v.avg b) (1 - B.v.avg b) with h|h
      · rw [min_eq_left h]
        exact one b (fun _ => (bitRange _).1) fun x y => abs_le.mpr
          ⟨by linarith [(show 0 ≤ b x from (bitRange _).1)],by linarith [(show 0 ≤ b y from (bitRange _).1)]⟩
      · rw [min_eq_right h]
        have h1 (x) : b x ≤ 1 := (bitRange _).2
        have hh := one (fun x => 1-b x) (fun x => sub_nonneg.mpr (h1 x)) fun x y =>
          abs_le.mpr ⟨by linarith [h1 y], by linarith [h1 x]⟩
        rwa [Law.sub,Law.const] at hh
    rw [be,ve]
    constructor
    · linarith [step.1, mul_le_mul_of_nonneg_left cut hc.2.le, mul_le_mul_of_nonneg_left ex hc.2.le]
    · intro h
      change B.v.avg b ≤ 1/2 at h
      rw [min_eq_left (by linarith)] at ex
      have small := step.2 ((B.v.mono (g := b) (fun x => by
        rcases cases' x with ⟨_,hb,hg'⟩|⟨_,hb,_⟩
        · simp [hb,hg',bit]
        · rw [hb]; exact (bitRange _).2)).trans h)
      dsimp only [g] at small
      rw [Law.sub,Law.mul] at small
      change B.v.avg f - c * B.v.avg b ≤ 50 * B.boundary g at small
      linarith [mul_le_mul_of_nonneg_left ex hc.2.le]

theorem poincare (f : V → ℝ) : variation B.v f ≤ 100 * B.boundary f := by
  let : Nonempty V := by
    by_contra! h
    have := B.v.total
    simp at this
  let m := univ.inf' univ_nonempty f
  let g := fun x => f x - m
  have h := (B.coarea g (fun x => sub_nonneg.mpr (inf'_le _ (mem_univ x)))
    (univ.image g) (fun x _ => mem_image_of_mem _ (mem_univ x))).1
  simpa only [variation,boundary,g,sub_sub_sub_cancel_right] using h

theorem above (f : V → ℝ) (r : ℝ) (h : B.v.avg (fun x => bit (r < f x)) ≤ 1/2) :
    B.v.avg f ≤ r + 50 * B.boundary f := by
  let g := fun x => max (f x - r) 0
  have h1 := (B.coarea g (fun x => le_max_right _ _)
    (univ.image g) (fun x _ => mem_image_of_mem _ (mem_univ x))).2
    (by simpa [g,sub_pos] using h)
  have h2 : B.boundary g ≤ B.boundary f := by
    apply B.e.mono
    intro i
    unfold g
    simp only [max_def]
    split <;> split <;> apply abs_le.mpr <;> constructor <;>
      linarith [le_abs_self (f (B.l i) - f (B.r i)),neg_le_abs (f (B.l i) - f (B.r i))]
  have h3 := B.v.mono (f := fun x => f x - r) (g := g) (fun _ => le_max_left _ _)
  rw [Law.sub,Law.const] at h3
  linarith

def cut {T : Type} (u : T → T) (x y : T) := bit (u x ≠ u y)

theorem giant {T : Type} [Fintype T] (f : V → T)
    (h : 100 * B.e.avg (fun i => bit (f (B.l i) ≠ f (B.r i))) < 1) :
    ∃ z, 1/2 < B.v.avg (fun x => bit (f x = z)) := by
  by_contra! hn
  have hh (z : T) := B.expand fun x => f x = z
  have hj (z : T) : B.v.avg (fun x => bit (f x = z)) ≤
      50 * B.e.avg (fun i => |bit (f (B.l i) = z) - bit (f (B.r i) = z)|) := by
    have hx := hh z
    dsimp only at hx
    rwa [min_eq_left (by linarith [hn z])] at hx
  have hs := sum_le_sum (s := univ) (fun z _ => hj z)
  rw [← Law.sums,← mul_sum,← Law.sums] at hs
  have two (x y : T) : (∑ z : T, |bit (x = z) - bit (y = z)|) = 2 * bit (x ≠ y) := by
    by_cases hxy : x = y
    · simp [hxy,bit]
    have each (z) : |bit (x = z) - bit (y = z)| = bit (x = z) + bit (y = z) := by
      unfold bit
      split <;> split <;> norm_num
      exact (hxy (by grind)).elim
    simp only [each,sum_add_distrib]
    norm_num [bit,hxy]
  simp only [two,Law.mul] at hs
  have one (x : T) : (∑ z : T, bit (x = z)) = 1 := by simp [bit]
  simp only [one,Law.const] at hs
  linarith
end Bundle
end Gap
