module
public import Gap.Origin
public import Mathlib.Data.Fintype.Option
public import Mathlib.Algebra.Order.Ring.Pow

@[expose] public section
noncomputable section
namespace Gap
open Finset Sum
open scoped Classical

namespace Matching
variable {F Y : Type} [Fintype F] [Nonempty F] (σ : Copies → Equiv.Perm F)

def move : Option Copies → F ⊕ F → F ⊕ F
  | none, x => x
  | some i, inl x => inr (σ i x)
  | some i, inr x => inl ((σ i).symm x)

def nextSet (s : Finset (F ⊕ F)) :=
  ((univ : Finset (Option Copies)) ×ˢ s).image fun p => move σ p.1 p.2

omit [Fintype F] [Nonempty F] in
theorem stay (s : Finset (F ⊕ F)) (i : Option Copies) {x} (h : x ∈ s) :
    move σ i x ∈ nextSet σ s :=
  mem_image.mpr ⟨(i,x),mem_product.mpr ⟨mem_univ _,h⟩,rfl⟩

omit [Fintype F] [Nonempty F] in
theorem grows (s : Finset (F ⊕ F)) : s ⊆ nextSet σ s :=
  fun _ h => stay σ s none h

theorem mass (s : Finset (F ⊕ F)) :
    (Fintype.card (F ⊕ F) : ℝ) * (Law.uniform (F ⊕ F)).avg (fun x => bit (x ∈ s)) =
    s.card := by
  rw [uniformSum,sumBits]
  congr 2
  ext
  simp

theorem growth (ex : expands σ) (s : Finset (F ⊕ F)) (h : s.card ≤ Fintype.card F) :
    (1 + 1/100 : ℝ) * s.card ≤ (nextSet σ s).card := by
  let v := Law.uniform (F ⊕ F)
  let p := Law.uniform (Copies × F)
  let a := fun x => bit (x ∈ s)
  let b := fun x => bit (x ∈ nextSet σ s)
  have hp : (0:ℝ) < Fintype.card (F ⊕ F) := by exact_mod_cast Fintype.card_pos
  have half : v.avg a ≤ 1/2 := by
    apply le_of_mul_le_mul_left _ hp
    rw [mass,Fintype.card_sum,Nat.cast_add]
    linarith [show (s.card : ℝ) ≤ Fintype.card F by exact_mod_cast h]
  have low : v.avg a ≤ 50 * p.avg (fun e => |a (endL e) - a (endR σ e)|) :=
    smallCut σ (Fintype.card_fin _) ex (fun x => x ∈ s) half
  have each (e : Copies × F) :
      |a (endL e) - a (endR σ e)| ≤
        (b (endL e) - a (endL e)) + (b (endR σ e) - a (endR σ e)) := by
    have lr (h : endL e ∈ s) : endR σ e ∈ nextSet σ s := stay σ s (some e.1) h
    have rl (h : endR σ e ∈ s) : endL e ∈ nextSet σ s := by
      simpa [move,endL,endR] using stay σ s (some e.1) h
    by_cases l : endL e ∈ s
    · have l' := grows σ s l
      by_cases r : endR σ e ∈ s <;> norm_num [a,b,bit,l,r,l',lr l]
    by_cases r : endR σ e ∈ s
    · norm_num [a,b,bit,l,r,rl r,grows σ s r]
    · simp only [a,b,bit,ite_eq_right l,ite_eq_right r]
      split <;> split <;> norm_num
  have hr := p.mono each
  rw [show p = Law.uniform (Copies × F) by rfl,regular σ (fun x => b x - a x),Law.sub] at hr
  have le : (1+1/100:ℝ) * v.avg a ≤ v.avg b := by
    unfold v p at *
    linarith only [low,hr]
  rw [← mass s,← mass (nextSet σ s),mul_left_comm]
  exact mul_le_mul_of_nonneg_left le hp.le

def ball (x : F ⊕ F) : ℕ → Finset (F ⊕ F)
  | 0 => {x}
  | k+1 => nextSet σ (ball x k)

omit [Fintype F] [Nonempty F] in
theorem upper (x : F ⊕ F) (k : ℕ) : (ball σ x k).card ≤ 2^(7*k) := by
  induction k with
  | zero => simp [ball]
  | succ k ih =>
    rw [ball,nextSet]
    apply card_image_le.trans
    rw [card_product,card_univ,Fintype.card_option,Fintype.card_fin,Nat.mul_succ,pow_add,mul_comm]
    exact Nat.mul_le_mul ih (by norm_num)

theorem big (ex : expands σ) {l : ℕ} (size : Fintype.card F = 2^l) (x : F ⊕ F) :
    Fintype.card F < (ball σ x (100*(l+1))).card := by
  by_contra! h
  have aux (k : ℕ) (hk : (ball σ x k).card ≤ Fintype.card F) :
      (1 + 1/100 : ℝ)^k ≤ (ball σ x k).card := by
    induction k with
    | zero => simp [ball]
    | succ k ih =>
      rw [ball] at hk ⊢
      rw [pow_succ']
      exact (mul_le_mul_of_nonneg_left (ih ((card_le_card (grows σ _)).trans hk))
        (by norm_num)).trans (growth σ ex _ ((card_le_card (grows σ _)).trans hk))
  have a := aux _ h
  have b : (2 : ℝ) ≤ (1+1/100:ℝ)^100 := by
    convert one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1/100) 100 using 1
    norm_num
  rw [pow_mul] at a
  have c := (pow_le_pow_left₀ (by norm_num) b (l+1)).trans a
  rw [size] at h
  have e : 2^(l+1) ≤ (ball σ x (100*(l+1))).card := by exact_mod_cast c
  rw [pow_succ] at e
  have : 0 < 2^l := by positivity
  omega

omit [Fintype F] [Nonempty F] in
theorem within (d : Distance Y) (f : F ⊕ F → Y)
    (edge : ∀ e, d.D (f (endL e)) (f (endR σ e)) ≤ 1)
    (x y : F ⊕ F) (k : ℕ) (h : y ∈ ball σ x k) : d.D (f x) (f y) ≤ k := by
  induction k generalizing y with
  | zero =>
    simp only [ball,mem_singleton] at h
    simp [h,d.refl]
  | succ k ih =>
    rw [ball,nextSet] at h
    obtain ⟨⟨i,u⟩,hu,rfl⟩ := mem_image.mp h
    have step : d.D (f u) (f (move σ i u)) ≤ 1 := by
      cases i with
      | none => simp [move,d.refl]
      | some i =>
        cases u with
        | inl v => exact edge (i,v)
        | inr v =>
          rw [d.symm]
          simpa [move,endL,endR] using edge (i,(σ i).symm v)
    rw [Nat.cast_succ]
    exact (d.tri _ (f u) _).trans (add_le_add (ih u (mem_product.mp hu).2) step)

omit [Fintype F] [Nonempty F] in
theorem common (d : Distance Y) (f : F ⊕ F → Y)
    (edge : ∀ e, d.D (f (endL e)) (f (endR σ e)) ≤ 1) (x y : F ⊕ F) (k : ℕ)
    (meet : ¬ Disjoint (ball σ x k) (ball σ y k)) :
    d.D (f x) (f y) ≤ (k : ℝ) + k := by
  obtain ⟨z,hx,hy⟩ := not_disjoint_iff.mp meet
  have a := within σ d f edge x z k hx
  have b := within σ d f edge y z k hy
  rw [d.symm (f y)] at b
  exact (d.tri _ (f z) _).trans (add_le_add a b)

theorem diameter (ex : expands σ) {l : ℕ} (size : Fintype.card F = 2^l) (hl : 1 ≤ l)
    (d : Distance Y) (f : F ⊕ F → Y)
    (edge : ∀ e, d.D (f (endL e)) (f (endR σ e)) ≤ 1)
    (x y : F ⊕ F) : d.D (f x) (f y) + 2 ≤ 1000 * l := by
  let k := 100*(l+1)
  have meet : ¬ Disjoint (ball σ x k) (ball σ y k) := by
    intro hd
    have h := card_le_univ (ball σ x k ∪ ball σ y k)
    rw [card_union_of_disjoint hd,Fintype.card_sum] at h
    exact (Nat.add_lt_add (big σ ex size x) (big σ ex size y)).not_ge h
  have a := common σ d f edge x y k meet
  unfold k at a
  push_cast at a
  linarith [show (1:ℝ) ≤ l by exact_mod_cast hl]

omit [Nonempty F] in
theorem ballCap {l : ℕ} (size : Fintype.card F = 2^l) (d : F ⊕ F → F ⊕ F → ℝ)
    (paths : ∀ x y (k : ℕ), d x y ≤ k / 16 → y ∈ ball σ x (k/16))
    (x : F ⊕ F) : (univ.filter fun y => d x y ≤ l/16).card ≤ Fintype.card F := by
  rw [size]
  exact (card_le_card (t := ball σ x (l/16)) (fun y h => paths x y l (mem_filter.mp h).2)).trans
    ((upper σ x _).trans (Nat.pow_le_pow_right (by decide) (by omega)))
end Matching
end Gap
