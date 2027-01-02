module
public import Gap.Lift
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

@[expose] public section
noncomputable section
namespace Gap
open Finset Real
open scoped Classical

variable {B F V : Type} [Fintype B] [Fintype F]
namespace ListEvent

def used (s : Finset (B × F)) (b : B) := univ.filter fun x => (b,x) ∈ s

omit [Fintype B] in
theorem remaining (s : Finset (B × F)) (b : B) :
    (used s b).card + (free s b).card = Fintype.card F := by
  unfold used free
  rw [card_filter_add_card_filter_not,card_univ]

def hits (s : Finset (B × F)) (Y : Finset F) :=
  univ.filter fun w : Lift B F => ∀ e ∈ s, w e.1 e.2 ∈ Y

theorem hitStep (s : Finset (B × F)) (b : B) (x : F) (hx : (b,x) ∉ s) (Y : Finset F) :
    (hits (insert (b,x) s) Y).card * (free s b).card ≤
    (hits s Y).card * (Y.card - (used s b).card) := by
  let W := fun w : Lift B F => Y \ (used s b).image (w b)
  have count : ((hits s Y).sigma W).card = (hits s Y).card * (Y.card - (used s b).card) := by
    rw [card_sigma]
    have hh (w) (h : w ∈ hits s Y) : (W w).card = Y.card - (used s b).card := by
      have sub : (used s b).image (w b) ⊆ Y := by
        intro u hu
        obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
        exact (mem_filter.mp h).2 (b,v) (mem_filter.mp hv).2
      unfold W
      rw [card_sdiff_of_subset sub,card_image_of_injective _ (w b).injective]
    rw [sum_congr rfl hh,sum_const,smul_eq_mul]
  rw [← count,← card_product]
  apply card_le_card_of_injOn (fun z => Sigma.mk (β := fun _ : Lift B F => F)
    (switch z.1 b x z.2) (z.1 b x))
  · rintro ⟨w,y⟩ h
    obtain ⟨hw,hy⟩ := mem_product.mp h
    have keep (c : B) (z : F) (hz : (c,z) ∈ s) : switch w b x y c z = w c z := by
      by_cases h : c = b
      · subst c
        have nx : z ≠ x := by rintro rfl; exact hx hz
        have ny : z ≠ y := by rintro rfl; exact (mem_filter.mp hy).2 hz
        simp [switch,Equiv.swap_apply_of_ne_of_ne nx ny]
      · simp [switch,h]
    have hx' : w b x ∈ Y := (mem_filter.mp hw).2 (b,x) (mem_insert_self _ _)
    apply mem_sigma.mpr
    constructor
    · apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      rintro ⟨c,z⟩ hz
      change switch w b x y c z ∈ Y
      rw [keep c z hz]
      exact (mem_filter.mp hw).2 (c,z) (mem_insert_of_mem hz)
    · change w b x ∈ W (switch w b x y)
      apply mem_sdiff.mpr
      refine ⟨hx',?_⟩
      intro hh
      obtain ⟨z,hz,hz'⟩ := mem_image.mp hh
      have hz0 := (mem_filter.mp hz).2
      rw [keep b z hz0] at hz'
      exact hx ((w b).injective hz' ▸ hz0)
  · rintro ⟨w,y⟩ _ ⟨v,z⟩ _ he
    have h1 : switch w b x y = switch v b x z := congrArg Sigma.fst he
    have h2 : w b x = v b x := congrArg (fun p : Σ _ : Lift B F, F => p.2) he
    have yz : y = z := by
      apply (switch v b x z b).injective
      conv_lhs => rw [← h1]
      simp [switch,h2]
    subst z
    have hh := congrArg (fun u => switch u b x y) h1
    simp only [involution] at hh
    rw [hh]

theorem hitProbability [Nonempty F] (s : Finset (B × F)) (Y : Finset F) :
    ((hits s Y).card : ℝ) / Fintype.card (Lift B F) ≤
      ((Y.card : ℝ) / Fintype.card F)^s.card := by
  induction s using Finset.induction_on with
  | empty =>
    simp [hits]
  | @insert p s hx ih =>
    obtain ⟨b,x⟩ := p
    have hp : 0 < (free s b).card := card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
    have ratio : (Y.card - (used s b).card) * Fintype.card F ≤ Y.card * (free s b).card := by
      by_cases h : (used s b).card ≤ Y.card
      · have h' := Nat.mul_le_mul_left (used s b).card (card_le_univ Y)
        rw [Nat.sub_mul]
        apply Nat.sub_le_iff_le_add.mpr
        nlinarith [remaining s b]
      · simp [Nat.sub_eq_zero_of_le (le_of_not_ge h)]
    have h : (hits (insert (b,x) s) Y).card * Fintype.card F ≤ (hits s Y).card * Y.card := by
      apply Nat.le_of_mul_le_mul_right _ hp
      rw [Nat.mul_right_comm, Nat.mul_assoc (hits s Y).card]
      exact (Nat.mul_le_mul_right _ (hitStep s b x hx Y)).trans
        ((Nat.mul_assoc _ _ _).trans_le (Nat.mul_le_mul_left _ ratio))
    rw [card_insert_of_notMem hx,pow_succ]
    apply le_trans _ (mul_le_mul_of_nonneg_right ih (by positivity))
    rw [div_mul_div_comm,div_le_div_iff₀ (by positivity) (by positivity),← mul_assoc,
      mul_right_comm _ (Fintype.card (Lift B F) : ℝ)]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by positivity)

variable (A : ListEvent B F)

theorem tilted [Nonempty F] (bound : ∀ b, 4*(used A.rows b).card ≤ Fintype.card F) :
    A.weight ≤ (2 / (Fintype.card F : ℝ))^A.rows.card := by
  have hp : (0:ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  have aux (s : Finset (B × F)) (sub : s ⊆ A.rows) :
      ((A.compatible s (fun _ => True)).card : ℝ) / Fintype.card (Lift B F) *
      exp (s.card / 1000 : ℝ) ≤ (2 / (Fintype.card F : ℝ))^s.card := by
    induction s using Finset.induction_on with
    | empty =>
      simp [compatible]
    | @insert e s he ih =>
      obtain ⟨b,x⟩ := e
      have hs := (subset_insert (b,x) s).trans sub
      have h1 := A.remove s (fun _ => True) b x (by simp) he
      have h2 : (used s b).card ≤ (used A.rows b).card := by
        apply card_le_card
        intro y hy
        exact mem_filter.mpr ⟨mem_univ _,hs (mem_filter.mp hy).2⟩
      have h3 : 3 * Fintype.card F ≤ 4 * (free s b).card := by
        have := remaining s b
        have := bound b
        omega
      have h4 : exp (1/1000) * Fintype.card F ≤ 2 * (free s b).card := by
        have hh : (3:ℝ)*Fintype.card F ≤ 4*(free s b).card := by exact_mod_cast h3
        have ee : exp (1/1000) ≤ 3/2 := (exp_bound_div_one_sub_of_interval
          (by norm_num) (by norm_num)).trans (by norm_num)
        nlinarith
      have h5 : ((A.compatible (insert (b,x) s) (fun _ => True)).card : ℝ) *
          exp (1/1000) * Fintype.card F ≤ (A.compatible s (fun _ => True)).card * (2:ℝ) := by
        rw [mul_assoc]
        apply (mul_le_mul_of_nonneg_left h4 (by positivity)).trans
        rw [mul_left_comm,mul_comm _ (2:ℝ)]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast h1) (by norm_num)
      rw [card_insert_of_notMem he,pow_succ,Nat.cast_add,Nat.cast_one,add_div,exp_add]
      apply le_trans _ (mul_le_mul_of_nonneg_right (ih hs) (by positivity))
      field_simp
      exact h5
  have h := aux A.rows Subset.rfl
  have eq : A.compatible A.rows (fun _ => True) = univ.filter A.holds := by
    ext; simp [member,holds]
  rw [eq] at h
  exact h
end ListEvent

namespace Base
variable (G : Base V B)
theorem sparseWeight [Nonempty F] (A : ListEvent B F) (U : Finset (V × F)) (h : cap U)
    (sub : A.rows ⊆ G.induced A.target U) (hn : 4^10 ≤ Fintype.card F) :
    A.weight ≤ (2 / (Fintype.card F : ℝ))^A.rows.card := by
  apply A.tilted
  intro b
  have hc : (ListEvent.used A.rows b).card ≤ (U.filter fun x => x.1 = G.src b).card := by
    apply card_le_card_of_injOn (fun y => (G.src b,y))
    · intro y hy
      exact mem_filter.mpr ⟨(mem_filter.mp (sub (mem_filter.mp hy).2)).2.1,rfl⟩
    · intro x _ y _ he
      exact (Prod.mk.inj he).2
  apply (pow_le_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) (by decide : 10 ≠ 0)).mp
  rw [mul_pow]
  exact (Nat.mul_le_mul hn ((Nat.pow_le_pow_left hc 10).trans (h _))).trans_eq (pow_succ' _ 9).symm
end Base
end Gap
