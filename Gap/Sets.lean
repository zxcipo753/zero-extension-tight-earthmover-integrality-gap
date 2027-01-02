module
public import Gap.Spread
public import Gap.Transport

@[expose] public section
noncomputable section
namespace Gap
open Finset
open scoped Classical


variable {T U V W Ω Z : Type} [Fintype Ω] [Fintype Z]

/-- Selecting representatives keeps the part-name type equal to the point type. -/
def name {Y : Type} (f : V → Y) (v : V) : V :=
  Classical.choose (show ∃ w, f w = f v from ⟨v,rfl⟩)

theorem sameName {Y : Type} (f : V → Y) (v w : V) :
    name f v = name f w ↔ f v = f w := by
  have h (x) : f (name f x) = f x :=
    Classical.choose_spec (show ∃ t, f t = f x from ⟨x,rfl⟩)
  constructor
  · intro he; rw [← h v,he,h]
  · intro he
    unfold name
    congr 1
    exact funext fun _ => by rw [he]

def pairLaw (p : Law Ω) (r : Ω → Law Z) : Law (Ω × Z) :=
  p.bind (fun w => (r w).bind (fun z => Law.atom (w,z)))

theorem pairAvg (p : Law Ω) (r : Ω → Law Z) (f : Ω × Z → ℝ) :
    (pairLaw p r).avg f = p.avg fun w => (r w).avg fun z => f (w,z) := by
  simp [pairLaw]

structure Round (d : Distance T) (e : Distance U) (Ω : Type) [Fintype Ω] (b c : ℝ) where
  p : Law Ω
  map : Ω → T → U
  contraction : ∀ x y, b * p.avg (fun w => e.D (map w x) (map w y)) ≤ d.D x y
  back : ∀ w x y, d.D x y ≤ b * e.D (map w x) (map w y) + c

namespace Round
variable {d : Distance T} {e : Distance U} {b c : ℝ} (R : Round d e Ω b c)

def comp {g : Distance W} {b' c' : ℝ} (S : Round e g Z b' c') (hb : 0 ≤ b) :
    Round d g (Ω × Z) (b*b') (b*c'+c) where
  p := pairLaw R.p fun _ => S.p
  map w := S.map w.2 ∘ R.map w.1
  contraction x y := by
    rw [pairAvg,mul_assoc,← Law.mul]
    exact (mul_le_mul_of_nonneg_left (R.p.mono (fun w =>
      S.contraction (R.map w x) (R.map w y))) hb).trans (R.contraction x y)
  back w x y := by
    simp only [Function.comp_apply]
    linarith [R.back w.1 x y,mul_le_mul_of_nonneg_left
      (S.back w.2 (R.map w.1 x) (R.map w.1 y)) hb]

/-- The one-level partition may be built after seeing the rounded list. -/
def pullSets (R : Round d e Ω b c) {L : ℝ} (hb : 0 < b) (hc : c ≤ 3008*b*L)
    (P : (V → U) → Partition V Z)
    (diam : ∀ f w x y, (P f).part w x = (P f).part w y → e.D (f x) (f y) ≤ 1002*L)
    (sep : ∀ f x y, L * (P f).sep x y ≤ 40960 * e.D (f x) (f y)) :
    SmallSets d V (Ω × Z) (b*L) where
  sample f :=
    { law := pairLaw R.p fun w => (P (R.map w ∘ f)).law
      part := fun w => (P (R.map w.1 ∘ f)).part w.2 }
  diameter f w x y h := by
    have h1 := diam (R.map w.1 ∘ f) w.2 x y h
    simp only [Function.comp_apply] at h1
    linarith [R.back w.1 (f x) (f y),mul_le_mul_of_nonneg_left h1 hb.le]
  separate f x y := by
    simp only [Partition.sep,pairAvg]
    have h := R.p.mono fun w => sep (R.map w ∘ f) x y
    rw [Law.mul,Law.mul] at h
    unfold Partition.sep at h
    simp only [Function.comp_apply] at h
    linarith only [mul_le_mul_of_nonneg_left h hb.le,R.contraction (f x) (f y)]

def pullBalls {r : ℝ} (hb : 0 < b) (hc : c ≤ b*r/8)
    (near : ∀ w x y, d.D x y ≤ 32*(b*r) → e.D (R.map w x) (R.map w y) ≤ 32*r+3)
    (P : U → Partition U Z)
    (diam : ∀ t w x y, e.D x t ≤ 32*r+3 → e.D y t ≤ 32*r+3 →
      (P t).part w x = (P t).part w y → e.D x y ≤ r/8)
    (sep : ∀ t x y, e.D x t ≤ 32*r+3 → e.D y t ≤ 32*r+3 →
      r * (P t).sep x y ≤ 40960 * e.D x y) :
    Balls d (Ω × Z) (b*r) where
  P t :=
    { law := pairLaw R.p fun w => (P (R.map w t)).law
      part := fun w => name ((P (R.map w.1 t)).part w.2 ∘ R.map w.1) }
  diameter t w x y hx hy h := by
    have hh := diam _ w.2 _ _ (near w.1 x t hx) (near w.1 y t hy) ((sameName ((P (R.map w.1 t)).part w.2 ∘ R.map w.1) x y).mp h)
    linarith [R.back w.1 x y,mul_le_mul_of_nonneg_left hh hb.le]
  separate t x y hx hy := by
    simp only [Partition.sep,pairAvg,ne_eq,sameName,Function.comp_apply]
    have h := R.p.mono fun w => sep _ _ _ (near w x t hx) (near w y t hy)
    rw [Law.mul,Law.mul] at h
    unfold Partition.sep at h
    linarith only [mul_le_mul_of_nonneg_left h hb.le,R.contraction x y]
end Round

/-- Combining two local partitions with a random near/far test. -/
def paste (p : Law Ω) (near : Ω → V → Bool) (left right : Partition V Z) :
    Partition V (Ω × Z × Z) where
  law := pairLaw p fun _ => pairLaw left.law fun _ => right.law
  part w := name fun x => (near w.1 x, if near w.1 x then left.part w.2.1 x else right.part w.2.2 x)

theorem pasteBound (p : Law Ω) (near : Ω → V → Bool) (left right : Partition V Z)
    (x y : V) (b c : ℝ) (h : p.avg (fun w => bit (near w x ≠ near w y)) ≤ b)
    (hl : ∀ w, near w x = true → near w y = true → left.sep x y ≤ c)
    (hr : ∀ w, near w x = false → near w y = false → right.sep x y ≤ c) (hc : 0 ≤ c) :
    (paste p near left right).sep x y ≤ b+c := by
  unfold Partition.sep paste
  rw [pairAvg]
  apply le_trans _ (add_le_add h (le_refl c))
  rw [← p.const c,← Law.add]
  apply p.mono
  intro w
  simp only [pairAvg,ne_eq,sameName,Prod.mk.injEq]
  cases hx : near w x <;> cases hy : near w y
  · simpa [Partition.sep,show bit False = 0 by simp [bit]] using hr w hx hy
  · simpa [bit] using hc
  · simpa [bit] using hc
  · simpa [Partition.sep,show bit False = 0 by simp [bit]] using hl w hx hy
end Gap
