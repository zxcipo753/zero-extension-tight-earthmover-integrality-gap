module
public import Gap.Exploration
@[expose] public section
noncomputable section
namespace Gap
open Finset
open scoped Classical
namespace Base
variable {V E F : Type} [Fintype E] [Fintype F] (B : Base V E) (l : ℕ)

def dense (A : ListEvent E F) := ∃ U : Finset (V × F), 2 ≤ U.card ∧ cap U ∧
  A.rows ⊆ B.induced A.target U ∧ (l+4096)*(U.card-1) < l*A.rows.card

omit [Fintype E] [Fintype F] in
theorem patternSize (A : ListEvent E F) : (pattern A.rows A.target).card = A.rows.card :=
  card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)

omit [Fintype E] [Fintype F] in
theorem patternEnds (A : ListEvent E F) :
    B.ends (pattern A.rows A.target) = A.rows.image B.first ∪ A.rows.image (B.last A.target) := by
  rw [ends,pattern,image_image,image_image];rfl

theorem endSub (A : ListEvent E F) (U : Finset (V × F)) (h : A.rows ⊆ B.induced A.target U) :
    B.ends (pattern A.rows A.target) ⊆ U := by
  rw [patternEnds]
  apply union_subset
  · exact image_subset_iff.mpr (fun _ hi => (mem_filter.mp (h hi)).2.1)
  · exact image_subset_iff.mpr (fun _ hi => (mem_filter.mp (h hi)).2.2)

theorem properBound (ok : B.Admissible) (A : ListEvent E F)
    (h : B.minimal l A.target A.rows) (s : Finset (E × F)) (hs : s.card < A.rows.card)
    (U : Finset (V × F)) (hu : cap U) (sub : s ⊆ B.induced A.target U) :
    l*s.card ≤ (l+4096)*(U.card-1) := by
  by_cases ha : 2 ≤ U.card
  · exact le_of_not_gt fun bad => h.2 s hs (Or.inl ⟨U,ha,hu,sub,bad⟩)
  have emp : s = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro e he
    obtain ⟨a,b⟩ := (mem_filter.mp (sub he)).2
    have eq := card_le_one.mp (show U.card ≤ 1 by omega) _ a _ b
    exact ok.loopless e.1 (Prod.mk.inj eq).1
  simp [emp]

theorem scanDense (ok : B.Admissible) (A : ListEvent E F)
    (h : B.minimal l A.target A.rows) (d : B.dense l A) (v : V × F)
    (hv : v ∈ B.ends (pattern A.rows A.target)) :
    B.Scan {v} (B.ports v) (pattern A.rows A.target) := by
  obtain ⟨U,_,capU,sub,bad⟩ := d
  refine ⟨?_,fun i _ hi => B.hasPort v i (by simpa only [mem_singleton] using hi)⟩
  intro W vw cl
  by_contra hn
  let f := fun i => B.first (F := F) i ∈ W
  have same (i) (hi : i ∈ A.rows) : f i ↔ B.last A.target i ∈ W :=
    cl (i,A.target i.1 i.2) (mem_image_of_mem _ hi)
  have existsFirst (x) (hx : x ∈ B.ends (pattern A.rows A.target)) :
      ∃ i ∈ A.rows, (x ∈ W ↔ f i) := by
    rw [patternEnds] at hx
    rcases mem_union.mp hx with hx|hx <;> obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    · exact ⟨_,hi,Iff.rfl⟩
    · exact ⟨_,hi,(same i hi).symm⟩
  obtain ⟨x,hx,hx'⟩ := not_subset.mp hn
  obtain ⟨i,hi,ei⟩ := existsFirst x hx
  obtain ⟨j,hj,ej⟩ := existsFirst v hv
  have ha : 0 < (A.rows.filter f).card :=
    card_pos.mpr ⟨j,mem_filter.mpr ⟨hj,ej.mp (vw (mem_singleton_self _))⟩⟩
  have hb : 0 < (A.rows.filter (fun i => ¬ f i)).card :=
    card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,mt ei.mpr hx'⟩⟩
  have add := card_filter_add_card_filter_not (s := A.rows) f
  have a := B.properBound l ok A h (A.rows.filter f) (by omega) (U ∩ W)
    (monoCap inter_subset_left capU) (by
      intro k hk
      obtain ⟨hk,hf⟩ := mem_filter.mp hk
      obtain ⟨b,c⟩ := (mem_filter.mp (sub hk)).2
      exact mem_filter.mpr ⟨mem_univ _,mem_inter.mpr ⟨b,hf⟩,mem_inter.mpr ⟨c,(same k hk).mp hf⟩⟩)
  have b := B.properBound l ok A h (A.rows.filter fun i => ¬ f i) (by omega) (U \ W)
    (monoCap sdiff_subset capU) (by
      intro k hk
      obtain ⟨hk,hf⟩ := mem_filter.mp hk
      obtain ⟨b,c⟩ := (mem_filter.mp (sub hk)).2
      exact mem_filter.mpr ⟨mem_univ _,mem_sdiff.mpr ⟨b,hf⟩,mem_sdiff.mpr ⟨c,mt (same k hk).mpr hf⟩⟩)
  apply bad.not_ge
  rw [← add,mul_add]
  apply (Nat.add_le_add a b).trans
  rw [← mul_add]
  have := card_sdiff_add_card_inter U W
  exact Nat.mul_le_mul_left _ (by omega)

theorem excess {m h : ℕ} (hl : 10000 ≤ l) (bad : (l+4096)*m < l*h) :
    (l/12+204)*m + 220 ≤ l/12*h := by
  have a : 4096*m < l*(h-m) := by rw [Nat.mul_sub];rw [add_mul] at bad;omega
  have p : 1 ≤ h-m := by
    by_contra! hh
    rw [show h-m = 0 by omega,mul_zero] at a
    omega
  have b := Nat.mul_le_mul_right (h-m) (show l ≤ 13*(l/12) by omega)
  rw [mul_assoc,Nat.mul_sub,Nat.mul_sub] at b
  have c := Nat.mul_le_mul_left l p
  rw [mul_one,Nat.mul_sub] at c
  rw [Nat.mul_sub] at a
  rw [add_mul]
  omega

variable [Nonempty F]

theorem discounted (hl : 10000 ≤ l) (size : Fintype.card F = 2^l) (A : ListEvent E F)
    (d : B.dense l A) (v : V × F) (hv : v ∈ B.ends (pattern A.rows A.target)) :
    2^220 * A.weight ≤ B.mass l (Fintype.card F) {v} (pattern A.rows A.target) := by
  obtain ⟨U,_,capU,sub,bad⟩ := d
  have c := card_le_card (B.endSub A U sub)
  have e := excess l hl bad
  have hn : 4^10 ≤ Fintype.card F := by
    rw [size,show 4^10 = 2^(20:ℕ) by norm_num]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  apply (mul_le_mul_of_nonneg_left (B.sparseWeight A U capU sub hn) (by positivity : (0:ℝ) ≤ 2^220)).trans
  rw [mass,tilt,penalty,patternSize,mul_pow,inv_pow,← pow_mul,← pow_mul]
  rw [mul_comm _ ((2 / (Fintype.card F : ℝ))^_),mul_assoc,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity),← pow_add]
  rw [card_sdiff_of_subset (singleton_subset_iff.mpr hv),card_singleton]
  apply pow_le_pow_right₀ (by norm_num)
  exact (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right c 1)) _).trans (by omega)

theorem sparseTotal (ok : B.Admissible) (hl : 10000 ≤ l) (size : Fintype.card F = 2^l)
    (v : V × F) (Q : Finset (B.Index l F))
    (h : ∀ i ∈ Q, v ∈ B.touch l i ∧ B.dense l (B.event l i)) :
    ∑ i ∈ Q, (B.event l i).weight ≤ 1/8000 := by
  have eq (i : B.Index l F) : pattern (B.event l i).rows (B.event l i).target = i.val :=
    (B.witness l i).choose_spec.2
  have mem (i) (hi : i ∈ Q) : v ∈ B.ends (pattern (B.event l i).rows (B.event l i).target) := by
    rw [patternEnds]; exact (h i hi).1
  have b := sum_le_sum (s := Q) (fun i hi => B.discounted l hl size _ (h i hi).2 v (mem i hi))
  simp only [eq,← mul_sum] at b
  let g : B.Index l F → Trace E F := fun i => i.val
  have inj : Function.Injective g := fun _ _ he => Subtype.ext he
  have e : ∑ R ∈ Q.image g, B.mass l (Fintype.card F) {v} R =
      ∑ i ∈ Q, B.mass l (Fintype.card F) {v} i.val := sum_image inj.injOn
  replace b := b.trans_eq e.symm
  have capV : cap ({v} : Finset (V × F)) := by
    intro w
    exact (Nat.pow_le_pow_left (card_filter_le _ _) 10).trans
      (by rw [card_singleton,one_pow];exact Nat.one_le_iff_ne_zero.mpr (by positivity))
  let k := (B.ports v).card + 201 * Fintype.card (Atom E F)
  have bound := explore ok hl size k (B.startValid v) capV (Q.image g) (by
    intro R hr
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hr
    have d := (h i hi).2
    have scan := B.scanDense l ok (B.event l i) (B.witness l i).choose_spec.1 d v (mem i hi)
    obtain ⟨U,_,capU,sub,_⟩ := d
    have inc := B.endSub _ _ sub
    have mv := inc (mem i hi)
    rw [eq] at inc scan
    exact ⟨scan,monoCap (union_subset (singleton_subset_iff.mpr mv) inc) capU,
      Nat.add_le_add_left (Nat.mul_le_mul_left _ (card_le_univ i.val)) _⟩)
  have c := b.trans (bound.trans (pow_le_pow_right₀ (by norm_num) (B.portCard ok v)))
  linarith only [c]
end Base
end Gap
