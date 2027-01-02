module
public import Gap.Lift
public import Gap.Sets
public import Mathlib.Data.Fintype.Sum

@[expose] public section
noncomputable section
namespace Gap
open Finset Sum
open scoped Classical

variable {T B F I Ω : Type} [Fintype T] [Fintype F] [Nonempty F] [Fintype I] [Nonempty I]

theorem uniformSum (f : F → ℝ) :
    (Fintype.card F : ℝ) * (Law.uniform F).avg f = ∑ x, f x := by
  have hp : (Fintype.card F : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [Law.avg,Law.uniform,mul_sum,hp]

omit [Nonempty F] in
theorem sumBits (P : F → Prop) :
    ∑ x, bit (P x) = ((univ.filter P).card : ℝ) := by
  classical
  simp [bit]

namespace Matching

variable (σ : I → Equiv.Perm F)

def endL (e : I × F) : F ⊕ F := inl e.2
def endR (e : I × F) : F ⊕ F := inr (σ e.1 e.2)

theorem rowAvg (f : F → ℝ) :
    (Law.uniform (I × F)).avg (fun e => f e.2) = (Law.uniform F).avg f := by
  have hp : (0:ℝ) < Fintype.card (I × F) := by exact_mod_cast Fintype.card_pos
  apply mul_left_cancel₀ hp.ne'
  rw [uniformSum,Fintype.sum_prod_type]
  change (∑ _ : I, ∑ x, f x) = _
  rw [sum_const,card_univ,nsmul_eq_mul,
    Fintype.card_prod,Nat.cast_mul,mul_assoc,uniformSum]

theorem colAvg (f : F → ℝ) :
    (Law.uniform (I × F)).avg (fun e => f (σ e.1 e.2)) = (Law.uniform F).avg f := by
  rw [← rowAvg (I := I) f]
  have hp : (0:ℝ) < Fintype.card (I × F) := by exact_mod_cast Fintype.card_pos
  apply mul_left_cancel₀ hp.ne'
  rw [uniformSum,uniformSum,Fintype.sum_prod_type,Fintype.sum_prod_type]
  exact sum_congr rfl fun i _ => Equiv.sum_comp (σ i) f

theorem regular (f : F ⊕ F → ℝ) :
    (Law.uniform (I × F)).avg (fun e => f (endL e) + f (endR σ e)) =
      2 * (Law.uniform (F ⊕ F)).avg f := by
  unfold endL endR
  rw [Law.add,rowAvg (I := I) (fun x => f (inl x)),colAvg σ (fun x => f (inr x))]
  have hp : (0:ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  apply mul_left_cancel₀ hp.ne'
  rw [mul_add,uniformSum,uniformSum,← Fintype.sum_sum_type,← uniformSum,
    Fintype.card_sum,Nat.cast_add]
  ring

def expands : Prop := ∀ X Y : Finset F, X.card + Y.card ≤ Fintype.card F →
  X.card + Y.card ≤ ∑ i, ∑ x, if (x ∈ X ↔ σ i x ∈ Y) then (0:ℕ) else 1

theorem smallCut (size : Fintype.card I = 100) (ex : expands σ) (S : F ⊕ F → Prop)
    (h : (Law.uniform (F ⊕ F)).avg (fun x => bit (S x)) ≤ 1/2) :
    (Law.uniform (F ⊕ F)).avg (fun x => bit (S x)) ≤
    50 * (Law.uniform (I × F)).avg (fun e => |bit (S (endL e)) - bit (S (endR σ e))|) := by
  let X := univ.filter (fun x => S (inl x))
  let Y := univ.filter (fun x => S (inr x))
  have count : (Fintype.card F + (Fintype.card F : ℝ)) *
      (Law.uniform (F ⊕ F)).avg (fun x => bit (S x)) = ((X.card + Y.card : ℕ) : ℝ) := by
    rw [← Nat.cast_add,← Fintype.card_sum,uniformSum,Fintype.sum_sum_type,
      sumBits,sumBits,Nat.cast_add]
  have hp : (0:ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  have cap : X.card + Y.card ≤ Fintype.card F := by
    have : ((X.card + Y.card : ℕ) : ℝ) ≤ Fintype.card F := by
      rw [← count]
      nlinarith
    exact_mod_cast this
  have cut : (Fintype.card (I × F) : ℝ) * (Law.uniform (I × F)).avg
      (fun e => |bit (S (endL e)) - bit (S (endR σ e))|) =
      ((∑ i, ∑ x, if (x ∈ X ↔ σ i x ∈ Y) then (0:ℕ) else 1 : ℕ) : ℝ) := by
    rw [uniformSum,Fintype.sum_prod_type]
    push_cast
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro x _
    by_cases hx : S (inl x) <;> by_cases hy : S (inr (σ i x)) <;>
      simp [bit,endL,endR,X,Y,hx,hy]
  have le := Nat.cast_le (α := ℝ) |>.mpr (ex X Y cap)
  rw [← count,← cut,Fintype.card_prod,size,Nat.cast_mul,Nat.cast_ofNat] at le
  apply le_of_mul_le_mul_left _ hp
  linarith only [le]

def bundle (size : Fintype.card I = 100) (ex : expands σ) : Bundle (F ⊕ F) (I × F) where
  v := Law.uniform _
  e := Law.uniform _
  l := endL
  r := endR σ
  regular := regular σ
  expand S := by
    dsimp only
    by_cases h : (Law.uniform (F ⊕ F)).avg (fun x => bit (S x)) ≤ 1/2
    · exact (min_le_left _ _).trans (smallCut σ size ex S h)
    have flip (x) : bit (¬S x) = 1 - bit (S x) := by by_cases hs : S x <;> simp [hs,bit]
    have h' : (Law.uniform (F ⊕ F)).avg (fun x => bit (¬ S x)) ≤ 1/2 := by
      simp only [flip,Law.sub,Law.const]
      linarith
    have hh := smallCut σ size ex (fun x => ¬ S x) h'
    have eq (x y) : |bit (¬ S x) - bit (¬ S y)| = |bit (S x) - bit (S y)| := by
      rw [flip,flip,sub_sub_sub_cancel_left,abs_sub_comm]
    simp only [eq] at hh
    rw [show (fun x => bit (¬ S x)) = (fun x => 1 - bit (S x)) from funext flip,
      Law.sub,Law.const] at hh
    exact (min_le_right _ _).trans hh

omit [Nonempty F] in
theorem ofCut (w : Lift B F) (D : Finset B)
    (cut : ∀ X Y : Finset F, X.card + Y.card ≤ Fintype.card F →
      X.card + Y.card ≤ Base.cutSize w D X Y) :
    expands (fun i : D => w i.val) := by
  intro X Y h
  rw [univ_eq_attach,sum_attach D (fun b => ∑ x, if (x ∈ X ↔ w b x ∈ Y) then (0:ℕ) else 1)]
  exact cut X Y h

variable [Nonempty T] [Fintype Ω]

theorem countSmall (size : Fintype.card I = 100) (ex : expands σ) (d : Distance T)
    (ν : F ⊕ F → Law T) {s : ℝ} (hs : 0 < s) (P : SmallSets d (F ⊕ F) Ω s)
    (budget : (Law.uniform (I × F)).avg
      (fun e => Plan.W d (ν (endL e)) (ν (endR σ e))) ≤ a * s / 100)
    (large : 4011 * s < d.F ((Law.uniform (F ⊕ F)).bind ν)) :
    (univ.filter (fun x => d.F (ν x) ≤ 4 * a * s)).card < Fintype.card F := by
  let W := fun e => Plan.W d (ν (endL e)) (ν (endR σ e))
  have ht (i) : d.test (ν (endL i)) (ν (endR σ i)) (W i) := by
    intro f hf
    exact (le_csSup (Plan.bounded _ _ _) ⟨f,hf,rfl⟩).trans (Plan.dual_le _ _ _)
  have h := (bundle σ size ex).bundle d ν W hs P ht budget large
  have hp : (0 : ℝ) < Fintype.card (F ⊕ F) := by exact_mod_cast Fintype.card_pos
  have h' := mul_lt_mul_of_pos_left h hp
  simp only [bundle,uniformSum,sumBits] at h'
  rw [Fintype.card_sum,Nat.cast_add] at h'
  have : ((univ.filter (fun x => d.F (ν x) ≤ 4 * a * s)).card : ℝ) < Fintype.card F := by
    linarith
  exact_mod_cast this
end Matching
end Gap
