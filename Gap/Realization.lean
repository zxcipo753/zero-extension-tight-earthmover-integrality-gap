module
public import Gap.Layer
@[expose] public section
noncomputable section
namespace Gap
open Finset Sum
open scoped Classical
variable {V E F : Type} [Fintype V] [Fintype E] [Fintype F]

namespace Base
variable (B : Base V E)
structure Admissible : Prop where
  loopless : ∀ i, B.src i ≠ B.dst i
  degree : ∀ v, (univ.filter fun i => B.src i = v ∨ B.dst i = v).card ≤ 200
  separate : ∀ D D', B.designated D → B.designated D' → ∀ i ∈ D, i ∈ D' → D = D'

def sparseLift (l : ℕ) (w : Lift E F) := ∀ U : Finset (V × F), 2 ≤ U.card → cap U →
  l*(B.induced w U).card ≤ (l+4096)*(U.card-1)

def Simple (w : Lift E F) := (∀ i, B.first i ≠ B.last w i) ∧
  ∀ i j, ((B.first i = B.first j ∧ B.last w i = B.last w j) ∨
    (B.first i = B.last w j ∧ B.last w i = B.first j)) → i = j

omit [Fintype V] in
theorem twoPoint (ok : B.Admissible) {l : ℕ} (hl : 4096 < l)
    (size : Fintype.card F = 2^l) (w : Lift E F) (sp : B.sparseLift l w) : B.Simple w := by
  have ne (i : E × F) : B.first i ≠ B.last w i := fun h => ok.loopless i.1 (Prod.mk.inj h).1
  refine ⟨ne,?_⟩
  intro i j h
  by_contra ij
  let U : Finset (V × F) := {B.first i,B.last w i}
  have cu : U.card = 2 := card_pair (ne i)
  have capU : cap U := by
    intro v
    rw [size,← pow_mul]
    exact (Nat.pow_le_pow_left ((card_filter_le U _).trans_eq cu) _).trans
      (Nat.pow_le_pow_right (by decide) (by omega))
  have sub : ({i,j} : Finset (E × F)) ⊆ B.induced w U := by
    have a : B.first i ∈ U := by simp [U]
    have b : B.last w i ∈ U := by simp [U]
    apply insert_subset_iff.mpr
    refine ⟨mem_filter.mpr ⟨mem_univ _,a,b⟩,?_⟩
    apply singleton_subset_iff.mpr
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    rcases h with ⟨f,g⟩|⟨f,g⟩
    · rw [← f,← g];exact ⟨a,b⟩
    · rw [← f,← g];exact ⟨b,a⟩
  have hi := (Nat.mul_le_mul_left l (card_le_card sub)).trans (sp U cu.ge capU)
  rw [card_pair ij,cu] at hi
  omega

omit [Fintype V] in
theorem allSets (ok : B.Admissible) {l : ℕ} (w : Lift E F) (sp : B.sparseLift l w)
    (U : Finset (V × F)) (h : cap U) :
    l*(B.induced w U).card ≤ (l+4096)*(U.card-1) := by
  by_cases ha : 2 ≤ U.card
  · exact sp U ha h
  have empty : B.induced w U = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨a,b⟩ := (mem_filter.mp hi).2
    have eq := card_le_one.mp (show U.card ≤ 1 by omega) _ a _ b
    exact ok.loopless i.1 (Prod.mk.inj eq).1
  simp [empty]
end Base

def UniformLoad (F : Type) [Fintype F] (l : ℕ) :=
  ∀ {V E : Type} [Fintype V] [Fintype E] (B : Base V E), B.Admissible →
    Base.light (B.event l (F := F)) (B.touch l)

namespace Network
variable (G : Network V E)

omit [Fintype V] in
theorem incidentBound (reg : G.Regular) (v : V) :
    (univ.filter fun i => G.l i = v ∨ G.r i = v).card ≤ 200 := by
  have a := portCount reg.left {v}
  have b := portCount reg.right {v}
  simp only [mem_singleton,card_singleton,one_mul] at a b
  rw [filter_or]
  exact (card_union_le _ _).trans (Nat.add_le_add a b)

variable (D : E → Prop)
def group (e : E) := univ.image (row D e)

omit [Fintype E] in
theorem rowInj (e : E) (h : D e) : Function.Injective (row D e) := by
  intro i j he
  simpa [row,h] using congrArg (fun z : multiple D => z.val.2) he

def baseOf : Base V (multiple D) where
  src := (G.copies D).l
  dst := (G.copies D).r
  designated S := ∃ e, D e ∧ group D e = S
  size := by
    rintro _ ⟨e,h,rfl⟩
    rw [group,card_image_of_injective _ (rowInj D e h),card_univ,Fintype.card_fin]
  parallel := by
    rintro _ ⟨e,_,rfl⟩ i hi j hj
    obtain ⟨a,_,rfl⟩ := mem_image.mp hi
    obtain ⟨b,_,rfl⟩ := mem_image.mp hj
    simp [copies]

omit [Fintype V] in
theorem legal (reg : (G.copies D).Regular) : (G.baseOf D).Admissible := by
  refine ⟨reg.distinct,(G.copies D).incidentBound reg,?_⟩
  rintro _ _ ⟨e,_,rfl⟩ ⟨f,_,rfl⟩ i hi hj
  obtain ⟨a,_,rfl⟩ := mem_image.mp hi
  obtain ⟨b,_,he⟩ := mem_image.mp hj
  have eq := congrArg (fun z : multiple D => z.val.1) he
  simp only [key] at eq
  rw [eq]

omit [Fintype V] [Fintype E] in
theorem insideTest {U : Finset V} {s : Finset E} {i : E} :
    i ∈ G.inside s U ↔ i ∈ s ∧ G.l i ∈ U ∧ G.r i ∈ U := mem_filter

omit [Fintype V] in
theorem inducedTest {B : Base V E} {w : Lift E F} {U : Finset (V × F)} {i : E × F} :
    i ∈ B.induced w U ↔ B.first i ∈ U ∧ B.last w i ∈ U := by simp [Base.induced]

theorem chooseSheet {l : ℕ} (size : Fintype.card F = 2^l) (load : UniformLoad F l)
    (reg : (G.copies D).Regular) :
    ∃ w : Lift (multiple D) F, (G.sheet D w).capped Prod.fst l ∧
      ∀ e, D e → Matching.expands (perm D w e) := by
  have ok := G.legal D reg
  obtain ⟨w,sp,cut⟩ := (G.baseOf D).lift l (load _ ok)
  refine ⟨w,?_,?_⟩
  · intro U h
    have eq : (G.sheet D w).inside univ U = (G.baseOf D).induced w U := by
      ext i; rw [insideTest,inducedTest,and_iff_right (mem_univ _)];rfl
    rw [thin,eq]
    exact (G.baseOf D).allSets ok w sp U (by unfold Base.cap; rw [size]; exact h)
  · intro e he X Y h
    have b := cut (group D e) X Y ⟨e,he,rfl⟩ h
    rw [Base.cutSize,group,sum_image (rowInj D e he).injOn] at b
    exact b

def top (σ : Copies → Equiv.Perm F) : Network (F ⊕ F) (Copies × F) :=
  ⟨Matching.endL,Matching.endR σ⟩

omit [Fintype F] in
theorem topRegular (σ : Copies → Equiv.Perm F) : (top σ).Regular := by
  refine ⟨⟨Prod.fst,?_⟩,⟨Prod.fst,?_⟩,?_,?_⟩
  · rintro ⟨i,x⟩ ⟨j,y⟩ h
    exact Prod.ext (Prod.mk.inj h).2 (inl.inj (Prod.mk.inj h).1)
  · rintro ⟨i,x⟩ ⟨j,y⟩ h
    obtain rfl : i = j := (Prod.mk.inj h).2
    exact Prod.ext rfl ((σ i).injective (inr.inj (Prod.mk.inj h).1))
  · rintro (x|x)
    · exact ⟨(0,x),Or.inl rfl⟩
    · exact ⟨(0,(σ 0).symm x),Or.inr (congrArg inr ((σ 0).apply_symm_apply x))⟩
  · intro e; simp [top,Matching.endL,Matching.endR]

def initialBase : Base Bool Copies :=
  ⟨fun _ => false,fun _ => true,fun S => S = univ,by rintro _ rfl; simp [Copies],
    fun _ _ _ _ _ _ => ⟨rfl,rfl⟩⟩

omit [Fintype V] in
theorem limitDegree (B : Base V E) (h : Fintype.card E ≤ 200) (v : V) :
    (univ.filter fun i => B.src i = v ∨ B.dst i = v).card ≤ 200 :=
  (card_le_univ _).trans h

omit [Fintype V] in
theorem capOfCard (U : Finset (V × F)) (h : U.card^10 ≤ Fintype.card F^9) : Base.cap U :=
  fun _ => (Nat.pow_le_pow_left (card_filter_le _ _) _).trans h

omit [Fintype V] in
theorem inducedMem (B : Base V E) (w : Lift E F) (U : Finset (V × F)) (i : E × F)
    (a : B.first i ∈ U) (b : B.last w i ∈ U) : i ∈ B.induced w U :=
  mem_filter.mpr ⟨mem_univ _,a,b⟩

theorem initialLegal : initialBase.Admissible := by
  refine ⟨fun _ => Bool.false_ne_true,limitDegree _ ?_,?_⟩
  · simp [Copies]
  · exact fun _ _ a b _ _ _ => a.trans b.symm

def tag : F ⊕ F → Bool × F := Sum.elim (fun x => (false,x)) (fun y => (true,y))

theorem chooseTop {l : ℕ} (size : Fintype.card F = 2^l) (load : UniformLoad F l) :
    ∃ σ : Copies → Equiv.Perm F, Matching.expands σ ∧ (top σ).localSparse l := by
  obtain ⟨σ,sp,cut⟩ := initialBase.lift l (load _ initialLegal)
  refine ⟨σ,fun X Y h => cut univ X Y rfl h,?_⟩
  intro U hu
  have cap : Base.cap (U.image tag) := by
    apply capOfCard
    rw [size]
    exact (Nat.pow_le_pow_left card_image_le _).trans hu
  have b := initialBase.allSets initialLegal σ sp _ cap
  have sub : (top σ).inside univ U ⊆ initialBase.induced σ (U.image tag) := by
    intro i hi
    obtain ⟨a,c⟩ := (top σ).ends hi
    exact inducedMem _ _ _ _ (mem_image_of_mem tag a) (mem_image_of_mem tag c)
  exact (Nat.mul_le_mul_left l (card_le_card sub)).trans (b.trans
    (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right card_image_le _)))

omit [Fintype F] in
theorem topMove (σ : Copies → Equiv.Perm F) (x y) (h : (top σ).adj x y) :
    ∃ i, Matching.move σ (some i) x = y := by
  obtain ⟨⟨i,u⟩,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := h
  · exact ⟨i,rfl⟩
  · exact ⟨i,by simp [top,Matching.endL,Matching.endR,Matching.move]⟩
end Network
end Gap
