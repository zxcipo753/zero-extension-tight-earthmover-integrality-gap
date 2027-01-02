module
public import Gap.Zones

@[expose] public section
noncomputable section
namespace Gap
open Finset
open scoped Classical
variable {V E W H : Type} {r : V → V → Prop} {x y z : V} {m n : ℕ}

theorem Route.concat (a : Route r x y m) (b : Route r y z n) : Route r x z (m+n) := by
  induction b with
  | here => exact a
  | extend _ h ih => exact .extend ih h

theorem Route.rev (s : ∀ a b, r a b → r b a) (a : Route r x y m) : Route r y x m := by
  induction a with
  | here => exact .here
  | @extend u v k _ h ih =>
    rw [Nat.add_comm]
    exact (Route.extend .here (s u v h)).concat ih

theorem Route.send {s : W → W → Prop} (f : V → W)
    (h : ∀ a b, r a b → s (f a) (f b)) (a : Route r x y m) :
    Route s (f x) (f y) m := by
  induction a with
  | here => exact .here
  | extend _ e ih => exact .extend ih (h _ _ e)

def linked (r : V → V → Prop) := ∀ a b, ∃ k, Route r a b k

structure Paths (r : V → V → Prop) where
  len : V → V → ℕ
  path : ∀ a b, Route r a b (len a b)
  least : ∀ a b k, Route r a b k → len a b ≤ k
  sym : ∀ a b, len a b = len b a

def shortest (sym : ∀ a b, r a b → r b a) (h : linked r) : Paths r where
  len a b := Nat.find (h a b)
  path a b := Nat.find_spec (h a b)
  least a b _ p := Nat.find_min' (h a b) p
  sym a b := le_antisymm (Nat.find_min' (h a b) ((Nat.find_spec (h b a)).rev sym))
    (Nat.find_min' (h b a) ((Nat.find_spec (h a b)).rev sym))

namespace Paths
variable (p : Paths r)

theorem zero (a : V) : p.len a a = 0 := Nat.eq_zero_of_le_zero (p.least a a 0 .here)

theorem triangle (a b c : V) : p.len a c ≤ p.len a b + p.len b c :=
  p.least _ _ _ ((p.path a b).concat (p.path b c))

def dist : Distance V where
  D a b := p.len a b
  refl a := by rw [p.zero,Nat.cast_zero]
  symm a b := by rw [p.sym]
  tri a b c := by exact_mod_cast p.triangle a b c

theorem strict (a b : V) (hne : a ≠ b) : 0 < p.dist.D a b := by
  have h : 0 < p.len a b := by
    by_contra! nh
    have q := p.path a b
    rw [Nat.eq_zero_of_le_zero nh] at q
    cases q
    exact hne rfl
  exact Nat.cast_pos.mpr h

theorem unit : unitMetric p.dist r := fun a b => ⟨_,p.path a b,rfl⟩

theorem edge (a b : V) (h : r a b) : p.dist.D a b ≤ 1 :=
  Nat.cast_le_one.mpr (p.least a b 1 (.extend .here h))
end Paths

namespace Network
variable (G : Network V E)

theorem flip (a b : V) (h : G.adj a b) : G.adj b a := by
  obtain ⟨e,h⟩ := h
  exact ⟨e,h.symm⟩

theorem link (e : E) : G.adj (G.l e) (G.r e) := ⟨e,Or.inl ⟨rfl,rfl⟩⟩

def ports (f : E → V) := ∃ c : E → Copies, Function.Injective fun e => (f e,c e)

structure Regular : Prop where
  left : ports G.l
  right : ports G.r
  incident : ∀ v, ∃ e, G.l e = v ∨ G.r e = v
  distinct : ∀ e, G.l e ≠ G.r e

variable [Fintype V] [Fintype E]

theorem edgeCount (h : G.Regular) : Fintype.card E ≤ 100 * Fintype.card V := by
  obtain ⟨_,hc⟩ := h.left
  simpa only [Fintype.card_prod,Fintype.card_fin,mul_comm] using Fintype.card_le_of_injective _ hc

def neighborhood (p : Paths G.adj) (s : Finset V) (k : ℕ) :=
  univ.filter fun y => ∃ x ∈ s, p.len x y ≤ k

omit [Fintype E] in
theorem inBall (p : Paths G.adj) (s : Finset V) (k : ℕ) (y : V) :
    y ∈ G.neighborhood p s k ↔ ∃ x ∈ s, p.len x y ≤ k := by simp [neighborhood]

omit [Fintype V] in
theorem portCount {f : E → V} (h : ports f) (s : Finset V) :
    (univ.filter fun i => f i ∈ s).card ≤ s.card * 100 := by
  obtain ⟨c,hc⟩ := h
  rw [← show (s ×ˢ (univ : Finset Copies)).card = s.card * 100 by simp [Copies]]
  exact card_le_card_of_injOn _ (fun _ hi => mem_product.mpr
    ⟨(mem_filter.mp hi).2,mem_univ _⟩) hc.injOn

theorem volume (h : G.Regular) (p : Paths G.adj) (s : Finset V) (k : ℕ) :
    (G.neighborhood p s k).card ≤ s.card * 2^(8*k) := by
  induction k with
  | zero =>
    simp only [mul_zero,pow_zero,mul_one]
    apply card_le_card
    intro y hy
    obtain ⟨x,hx,e⟩ := (G.inBall p _ _ _).mp hy
    have path := p.path x y
    rw [Nat.eq_zero_of_le_zero e] at path
    cases path
    exact hx
  | succ k ih =>
    let A := G.neighborhood p s k
    let L := univ.filter fun i => G.l i ∈ A
    let R := univ.filter fun i => G.r i ∈ A
    have sub : G.neighborhood p s (k+1) ⊆ A ∪ (L.image G.r ∪ R.image G.l) := by
      intro y hy
      obtain ⟨x,hx,e⟩ := (G.inBall p _ _ _).mp hy
      have aux (z : V) (n : ℕ) (b : Route G.adj x z n) (le : n ≤ k+1) :
          z ∈ A ∪ (L.image G.r ∪ R.image G.l) := by
        cases b with
        | here => exact mem_union_left _ ((G.inBall p _ _ _).mpr ⟨_,hx,by simp [p.zero]⟩)
        | @extend u v m a b =>
          have hu : u ∈ A := (G.inBall p _ _ _).mpr ⟨x,hx,(p.least _ _ _ a).trans (by omega)⟩
          apply mem_union_right
          obtain ⟨i,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := b
          · exact mem_union_left _ (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hu⟩,rfl⟩)
          · exact mem_union_right _ (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hu⟩,rfl⟩)
      exact aux y _ (p.path x y) e
    apply (card_le_card sub).trans
    apply (card_union_le _ _).trans
    apply (Nat.add_le_add_left (card_union_le _ _) _).trans
    have a : (L.image G.r).card ≤ A.card*100 := card_image_le.trans (portCount h.left A)
    have b : (R.image G.l).card ≤ A.card*100 := card_image_le.trans (portCount h.right A)
    rw [Nat.mul_succ,pow_add,← mul_assoc]
    change A.card ≤ _ at ih
    norm_num
    omega

def thin (l : ℕ) (U : Finset V) :=
  l * (G.inside univ U).card ≤ (l+4096)*(U.card-1)

def localSparse (l : ℕ) := ∀ U : Finset V, U.card^10 ≤ (2^l)^9 → G.thin l U

def restrict (S : Finset V) : Network V ↥(G.inside univ S) :=
  ⟨fun i => G.l i,fun i => G.r i⟩

omit [Fintype V] in
theorem restrictSparse (S : Finset V) (l : ℕ) (h : ∀ U ⊆ S, G.thin l U) :
    (G.restrict S).sparse univ l := by
  intro U
  have a : ((G.restrict S).inside univ U).card ≤ (G.inside univ (U ∩ S)).card := by
    apply card_le_card_of_injOn Subtype.val _ Subtype.val_injective.injOn
    intro i hi
    obtain ⟨hu,hv⟩ := (mem_filter.mp hi).2
    obtain ⟨hs,ht⟩ := (mem_filter.mp i.property).2
    exact mem_filter.mpr ⟨mem_univ _,mem_inter.mpr ⟨hu,hs⟩,mem_inter.mpr ⟨hv,ht⟩⟩
  have b := (Nat.mul_le_mul_left l a).trans ((h _ (inter_subset_right)).trans
    (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right (card_le_card inter_subset_left) 1)))
  exact_mod_cast b

omit [Fintype V] in
theorem routeIn (p : Paths G.adj) (S : Finset V) (x y : V) (k : ℕ)
    (path : Route G.adj x y k) (h : ∀ z, p.len x z ≤ k → z ∈ S) :
    Route (G.restrict S).adj x y k := by
  induction path with
  | here => exact .here
  | @extend u v n path step ih =>
    have hu := h u ((p.least _ _ _ path).trans (Nat.le_succ _))
    have hv := h v (p.least _ _ _ (.extend path step))
    apply Route.extend (ih fun z hz => h z (by omega))
    obtain ⟨i,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := step
    · exact ⟨⟨i,mem_filter.mpr ⟨mem_univ _,hu,hv⟩⟩,Or.inl ⟨rfl,rfl⟩⟩
    · exact ⟨⟨i,mem_filter.mpr ⟨mem_univ _,hv,hu⟩⟩,Or.inr ⟨rfl,rfl⟩⟩

def region [Nonempty V] (p : Paths G.adj) (S : Finset V) (l : ℕ)
    (sp : ∀ U ⊆ S, G.thin l U) (D : W → W → ℝ) (f : W → V) (c : ℝ)
    (back : ∀ a b, D a b ≤ p.dist.D (f a) (f b) + c)
    (pairs : W → W → Prop)
    (bounds : ∀ a b, pairs a b → (p.len (f a) (f b) : ℝ) ≤ D a b ∧
      ∀ z, p.len (f a) z ≤ p.len (f a) (f b) → z ∈ S) : Region D l c pairs where
  Y := V
  E := ↥(G.inside univ S)
  d := p.dist
  G := G.restrict S
  atPoint := f
  back := back
  unit i := p.edge _ _ (G.link i)
  sparse := G.restrictSparse S l sp
  path a b h := ⟨_,G.routeIn p S _ _ _ (p.path _ _) (bounds a b h).2,(bounds a b h).1⟩
end Network
end Gap
