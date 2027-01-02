module
public import Gap.Local
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Prod

@[expose] public section
noncomputable section
namespace Gap
open Finset
open scoped Classical


variable {B F : Type}
abbrev Lift (B F : Type) := B → Equiv.Perm F

structure ListEvent (B F : Type) where
  rows : Finset (B × F)
  target : Lift B F

namespace ListEvent
variable (A : ListEvent B F)

def holds (w : Lift B F) := ∀ e ∈ A.rows, w e.1 e.2 = A.target e.1 e.2

def conflict (C : ListEvent B F) :=
  ∃ b x y, (b,x) ∈ A.rows ∧ (b,y) ∈ C.rows ∧
    (x = y ∨ A.target b x = C.target b y)

def switch (w : Lift B F) (b : B) (x y : F) : Lift B F :=
  fun c => if c = b then (Equiv.swap x y).trans (w c) else w c

theorem involution (w : Lift B F) (b : B) (x y : F) :
    switch (switch w b x y) b x y = w := by
  funext c
  by_cases h : c = b
  · ext i; simp [switch,h]
  · simp [switch,h]

theorem preserve {C : ListEvent B F} {w : Lift B F} {b : B} {x y : F}
    (hn : ¬ A.conflict C) (hr : (b,x) ∈ A.rows)
    (hx : w b x = A.target b x) (hc : C.holds (switch w b x y)) : C.holds w := by
  rintro ⟨c,z⟩ hz
  have he : switch w b x y c z = C.target c z := hc (c,z) hz
  by_cases h : c = b
  · subst c
    have h1 : z ≠ x := fun e => hn ⟨b,x,z,hr,hz,Or.inl e.symm⟩
    have h2 : z ≠ y := by
      rintro rfl
      simp [switch,hx] at he
      exact hn ⟨b,x,z,hr,hz,Or.inr he⟩
    simpa [switch,Equiv.swap_apply_of_ne_of_ne h1 h2] using he
  · simpa [switch,h] using he

variable [Fintype B] [Fintype F]

def compatible (s : Finset (B × F)) (P : Lift B F → Prop) :=
  univ.filter fun w : Lift B F => (∀ e ∈ s, w e.1 e.2 = A.target e.1 e.2) ∧ P w

theorem member (s : Finset (B × F)) (P : Lift B F → Prop) (w : Lift B F) :
    w ∈ A.compatible s P ↔ (∀ e ∈ s, w e.1 e.2 = A.target e.1 e.2) ∧ P w := by
  simp [compatible]

def free (s : Finset (B × F)) (b : B) := univ.filter fun y => (b,y) ∉ s

theorem remove (s : Finset (B × F)) (P : Lift B F → Prop) (b : B) (x : F)
    (stable : ∀ w : Lift B F, ∀ y, w b x = A.target b x → P w → P (switch w b x y))
    (hx : (b,x) ∉ s) :
    (A.compatible (insert (b,x) s) P).card * (free s b).card ≤ (A.compatible s P).card := by
  rw [← card_product]
  apply card_le_card_of_injOn (fun z => switch z.1 b x z.2)
  · rintro ⟨w,y⟩ h
    obtain ⟨hw,hy⟩ := mem_product.mp h
    obtain ⟨hw',hp⟩ := (mem_filter.mp hw).2
    have he : w b x = A.target b x := hw' _ (mem_insert_self _ _)
    refine mem_filter.mpr ⟨mem_univ _,?_,stable w y he hp⟩
    rintro ⟨c,z⟩ hz
    have hz' : w c z = A.target c z := hw' (c,z) (mem_insert_of_mem hz)
    by_cases hc : c = b
    · subst c
      have h1 : z ≠ x := by rintro rfl; exact hx hz
      have h2 : z ≠ y := by rintro rfl; exact (mem_filter.mp hy).2 hz
      simpa [switch,Equiv.swap_apply_of_ne_of_ne h1 h2] using hz'
    · simpa [switch,hc] using hz'
  · rintro ⟨w,y⟩ hw ⟨v,z⟩ hv he
    change switch w b x y = switch v b x z at he
    have h1 : w b x = A.target b x :=
      (mem_filter.mp (mem_product.mp hw).1).2.1 _ (mem_insert_self _ _)
    have h2 : v b x = A.target b x :=
      (mem_filter.mp (mem_product.mp hv).1).2.1 _ (mem_insert_self _ _)
    have same : y = z := by
      apply (switch v b x z b).injective
      conv_lhs => rw [← he]
      simp [switch,h1,h2]
    subst z
    have hh := congrArg (fun r => switch r b x y) he
    simp only [involution] at hh
    rw [hh]

theorem restore (s : Finset (B × F)) (b : B) (x : F) (hx : (b,x) ∉ s) :
    (A.compatible s (fun _ => True)).card ≤
      (A.compatible (insert (b,x) s) (fun _ => True)).card * (free s b).card := by
  rw [← card_product]
  apply card_le_card_of_surjOn (fun z => switch z.1 b x z.2)
  intro w hw
  have h := ((A.member s (fun _ => True) w).mp hw).1
  let y := (w b).symm (A.target b x)
  have he : w b y = A.target b x := Equiv.apply_symm_apply _ _
  have hy : (b,y) ∉ s := by
    intro h'
    have hz : w b y = A.target b y := h (b,y) h'
    exact hx ((A.target b).injective (hz.symm.trans he) ▸ h')
  refine ⟨(switch w b x y,y),mem_product.mpr ⟨?_,mem_filter.mpr ⟨mem_univ _,hy⟩⟩,involution _ _ _ _⟩
  refine (A.member _ (fun _ => True) _).mpr ⟨?_,trivial⟩
  rintro ⟨c,z⟩ hz
  rcases mem_insert.mp hz with hz1|hz1
  · cases hz1; simpa [switch] using he
  · have hz' : w c z = A.target c z := h (c,z) hz1
    by_cases hc : c = b
    · subst c
      have h1 : z ≠ x := by rintro rfl;exact hx hz1
      have h2 : z ≠ y := by rintro rfl;exact hy hz1
      simpa [switch,Equiv.swap_apply_of_ne_of_ne h1 h2] using hz'
    · simpa [switch,hc] using hz'

theorem count (P : Lift B F → Prop)
    (stable : ∀ w : Lift B F, ∀ b x y, (b,x) ∈ A.rows →
      w b x = A.target b x → P w → P (switch w b x y))
    (s : Finset (B × F)) (hs : s ⊆ A.rows) :
    (A.compatible s P).card * Fintype.card (Lift B F) ≤
      (A.compatible s (fun _ => True)).card * (univ.filter P).card := by
  induction s using Finset.induction_on with
  | empty => simp [compatible,mul_comm]
  | @insert i s hi ih =>
    obtain ⟨b,x⟩ := i
    have hp : 0 < (free s b).card := card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
    have h1 := A.remove s P b x (fun w y => stable w b x y (hs (mem_insert_self _ _))) hi
    have h2 := A.restore s b x hi
    have h3 := ih ((subset_insert _ _).trans hs)
    apply le_of_mul_le_mul_right _ hp
    calc
      _ = _ := mul_right_comm _ _ _
      _ ≤ _ := Nat.mul_le_mul_right _ h1
      _ ≤ _ := h3
      _ ≤ _ := Nat.mul_le_mul_right _ h2
      _ = _ := mul_right_comm _ _ _
end ListEvent
end Gap
