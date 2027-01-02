module
public import Gap.Avoid
public import Mathlib.Data.Fintype.Powerset

@[expose] public section
noncomputable section
namespace Gap
open Finset
open scoped Classical


variable {V B F : Type} [Fintype V] [Fintype B] [Fintype F]

/-- Rows of a matching are indexed by the point in its source fiber. -/
structure Base (V B : Type) where
  src : B → V
  dst : B → V
  designated : Finset B → Prop
  size : ∀ D, designated D → D.card = 100
  parallel : ∀ D, designated D → ∀ b ∈ D, ∀ c ∈ D, src b = src c ∧ dst b = dst c

namespace Base
variable (G : Base V B) (L : ℕ)

def first (e : B × F) := (G.src e.1,e.2)
def last (w : Lift B F) (e : B × F) := (G.dst e.1,w e.1 e.2)
def cap (U : Finset (V × F)) := ∀ v : V,
  (U.filter fun x => x.1 = v).card ^ 10 ≤ Fintype.card F ^ 9

def induced (w : Lift B F) (U : Finset (V × F)) :=
  univ.filter fun e => G.first e ∈ U ∧ G.last w e ∈ U

def inner (w : Lift B F) (D : Finset B) (X Y : Finset F) :=
  univ.filter (fun e : B × F => e.1 ∈ D ∧ e.2 ∈ X ∧ w e.1 e.2 ∈ Y)

def cutSize (w : Lift B F) (D : Finset B) (X Y : Finset F) :=
  ∑ b ∈ D, ∑ x : F, if (x ∈ X ↔ w b x ∈ Y) then (0 : ℕ) else 1

theorem incidence (w : Lift B F) (D : Finset B) (X Y : Finset F) :
    2 * (inner w D X Y).card + cutSize w D X Y = D.card * (X.card + Y.card) := by
  have eq : inner w D X Y = (D ×ˢ (univ : Finset F)).filter
      (fun e => e.2 ∈ X ∧ w e.1 e.2 ∈ Y) := by
    ext; simp [inner]
  rw [eq,card_eq_sum_ones,Finset.sum_filter,Finset.sum_product]
  unfold cutSize
  rw [mul_sum,← sum_add_distrib]
  have each (b : B) : 2 * (∑ x : F, if x ∈ X ∧ w b x ∈ Y then (1:ℕ) else 0) +
      (∑ x : F, if (x ∈ X ↔ w b x ∈ Y) then (0 : ℕ) else 1) = X.card + Y.card := by
    rw [mul_sum,← sum_add_distrib]
    have h (x : F) : 2 * (if x ∈ X ∧ w b x ∈ Y then (1:ℕ) else 0) +
        (if (x ∈ X ↔ w b x ∈ Y) then 0 else 1) =
        (if x ∈ X then 1 else 0) + (if w b x ∈ Y then 1 else 0) := by
      by_cases hx : x ∈ X <;> by_cases hy : w b x ∈ Y <;> simp [hx,hy]
    simp only [h,sum_add_distrib]
    rw [Equiv.sum_comp (w b) (fun y => if y ∈ Y then (1:ℕ) else 0)]
    simp
  simp only [each,sum_const,smul_eq_mul]

def danger (w : Lift B F) (s : Finset (B × F)) :=
  (∃ U : Finset (V × F), 2 ≤ U.card ∧ cap U ∧ s ⊆ G.induced w U ∧
    (L+4096)*(U.card-1) < L*s.card) ∨
  ∃ D, ∃ X Y : Finset F, G.designated D ∧ X.card + Y.card ≤ Fintype.card F ∧
    s ⊆ inner w D X Y ∧ 99*(X.card+Y.card) < 2*s.card

def minimal (w : Lift B F) (s : Finset (B × F)) :=
  G.danger L w s ∧ ∀ t : Finset (B × F), t.card < s.card → ¬ G.danger L w t

/-- The image stores only the specified columns, so distinct completions
of the same prescription are counted once. -/
def pattern (s : Finset (B × F)) (w : Lift B F) :=
  s.image fun e => (e,w e.1 e.2)

def Index (F : Type) [Fintype F] :=
  {g : Finset ((B × F) × F) // ∃ w s, G.minimal L w s ∧ pattern s w = g}

instance (F : Type) [Fintype F] : Fintype (G.Index L F) := by unfold Index;infer_instance

omit [Fintype V] in
theorem witness (i : G.Index L F) : ∃ A : ListEvent B F,
    G.minimal L A.target A.rows ∧ pattern A.rows A.target = i.val := by
  obtain ⟨w,s,h,e⟩ := i.property
  exact ⟨⟨s,w⟩,h,e⟩

def event (i : G.Index L F) := (G.witness L i).choose

def touch (i : G.Index L F) :=
  let A := G.event L i
  A.rows.image G.first ∪ A.rows.image (G.last A.target)

omit [Fintype V] in
theorem pos (i : G.Index L F) : (G.touch L i).Nonempty := by
  have h : G.danger L (G.event L i).target (G.event L i).rows :=
    (G.witness L i).choose_spec.1.1
  have hp : 0 < (G.event L i).rows.card := by
    by_contra! hn
    have hz := Nat.eq_zero_of_le_zero hn
    rw [danger,hz] at h
    simp at h
  obtain ⟨e,he⟩ := card_pos.mp hp
  exact ⟨_,mem_union_left _ (mem_image_of_mem _ he)⟩
omit [Fintype V] in
theorem countSize (i : G.Index L F) : (G.touch L i).card ≤ 2 * (G.event L i).rows.card := by
  rw [two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
omit [Fintype V] in
theorem meet (i j : G.Index L F) (h : (G.event L i).conflict (G.event L j)) :
    ¬Disjoint (G.touch L i) (G.touch L j) := by
  obtain ⟨b,x,y,hx,hy,hxy⟩ := h
  apply not_disjoint_iff.mpr
  rcases hxy with e|e
  · subst y
    exact ⟨_,mem_union_left _ (mem_image_of_mem _ hx),mem_union_left _ (mem_image_of_mem _ hy)⟩
  · refine ⟨_,mem_union_right _ (mem_image_of_mem _ hx),mem_union_right _ ?_⟩
    exact mem_image.mpr ⟨_,hy,Prod.ext rfl e.symm⟩

omit [Fintype V] in
theorem good (w : Lift B F) (hw : ∀ i : G.Index L F, ¬(G.event L i).holds w)
    (s : Finset (B × F)) : ¬ G.danger L w s := by
  intro bad
  have ex : ∃ n, ∃ t, G.danger L w t ∧ t.card = n := ⟨_,s,bad,rfl⟩
  obtain ⟨t,ht,eq⟩ := Nat.find_spec ex
  have small : G.minimal L w t := ⟨ht,fun a ha h =>
    Nat.find_min ex (ha.trans_eq eq) ⟨a,h,rfl⟩⟩
  let i : G.Index L F := ⟨pattern t w,w,t,small,rfl⟩
  have e : pattern (G.event L i).rows (G.event L i).target = pattern t w :=
    (G.witness L i).choose_spec.2
  apply hw i
  intro r hr
  have hmem : (r,(G.event L i).target r.1 r.2) ∈ pattern t w := by
    rw [← e];exact mem_image_of_mem _ hr
  obtain ⟨a,_,ha⟩ := mem_image.mp hmem
  have he : a = r := (Prod.mk.inj ha).1
  subst a
  exact (Prod.mk.inj ha).2

def light {I K : Type} [Fintype I] (A : I → ListEvent B F) (points : I → Finset K) :=
  ∀ k, ∑ i ∈ univ.filter (fun i => k ∈ points i), (A i).weight ≤ 1/4000

omit [Fintype V] in
theorem lift (load : light (G.event L (F := F)) (G.touch L)) :
    ∃ w : Lift B F,
      (∀ U : Finset (V × F), 2 ≤ U.card → cap U →
        L*(G.induced w U).card ≤ (L+4096)*(U.card-1)) ∧
      ∀ D, ∀ X Y : Finset F, G.designated D → X.card + Y.card ≤ Fintype.card F →
        X.card + Y.card ≤ cutSize w D X Y := by
  obtain ⟨w,hw⟩ := ListEvent.avoidLists (G.event L (F := F)) (G.touch L) (G.pos L) (G.countSize L) (G.meet L) load
  refine ⟨w,?_,?_⟩
  · intro U hu capU
    exact le_of_not_gt fun h => G.good L w hw _ (Or.inl ⟨U,hu,capU,Subset.rfl,h⟩)
  · intro D X Y hd hxy
    have hh := incidence w D X Y
    rw [G.size D hd] at hh
    by_contra! h
    exact G.good L w hw _ (Or.inr ⟨D,X,Y,hd,hxy,Subset.rfl,by omega⟩)
end Base
end Gap
