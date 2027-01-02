module
public import Gap.Subdivision

@[expose] public section
noncomputable section
namespace Gap
open Finset Sum
open scoped Classical
variable {V E F W H : Type}

def reach (r : V → V → Prop) (a b : V) := ∃ k, Route r a b k

namespace Network
variable (G : Network V E)

theorem trans {a b c : V} (h : reach G.adj a b) (k : reach G.adj b c) : reach G.adj a c :=
  ⟨_,h.choose_spec.concat k.choose_spec⟩

theorem reverse {a b : V} (h : reach G.adj a b) : reach G.adj b a :=
  ⟨_,h.choose_spec.rev G.flip⟩

theorem single {a b : V} (h : G.adj a b) : reach G.adj a b := ⟨1,.extend .here h⟩

theorem linkedBy (P : Network W H) (π : V → W) (base : linked P.adj)
    (step : ∀ x y, P.adj (π x) y → ∃ z, π z = y ∧ G.adj x z)
    (fiber : ∀ x y, π x = π y → reach G.adj x y) : linked G.adj := by
  intro x y
  obtain ⟨n,h⟩ := base (π x) (π y)
  have aux (w : W) (k : ℕ) (path : Route P.adj (π x) w k) :
      ∃ z, π z = w ∧ Route G.adj x z k := by
    induction path with
    | here => exact ⟨x,rfl,.here⟩
    | extend _ e ih =>
      obtain ⟨z,rfl,hz⟩ := ih
      obtain ⟨v,hv,he⟩ := step z _ e
      exact ⟨v,hv,.extend hz he⟩
  obtain ⟨z,hz,he⟩ := aux _ _ h
  exact G.trans ⟨_,he⟩ (fiber z y hz)

theorem comparison (P : Network W H) (π : V → W) (p : Paths G.adj) (r : Paths P.adj)
    (step : ∀ x y, P.adj (π x) y → ∃ z, π z = y ∧ G.adj x z)
    {c : ℝ} (fiber : ∀ x y, π x = π y → p.dist.D x y ≤ c)
    (x y : V) : p.dist.D x y ≤ r.dist.D (π x) (π y) + c := by
  have aux (w : W) (k : ℕ) (path : Route P.adj (π x) w k) :
      ∃ z, π z = w ∧ Route G.adj x z k := by
    induction path with
    | here => exact ⟨x,rfl,.here⟩
    | extend _ e ih =>
      obtain ⟨z,rfl,hz⟩ := ih
      obtain ⟨v,hv,he⟩ := step z _ e
      exact ⟨v,hv,.extend hz he⟩
  obtain ⟨z,hz,he⟩ := aux _ _ (r.path (π x) (π y))
  exact (p.dist.tri x z y).trans (add_le_add (Nat.cast_le.mpr (p.least _ _ _ he)) (fiber _ _ hz))

theorem bundleReach [Fintype F] [Nonempty F] (σ : Copies → Equiv.Perm F)
    (ex : Matching.expands σ) {l : ℕ} (size : Fintype.card F = 2^l)
    (f : F ⊕ F → V) (edge : ∀ i, G.adj (f (Matching.endL i)) (f (Matching.endR σ i)))
    (x y : F ⊕ F) : reach G.adj (f x) (f y) := by
  have go (a b : F ⊕ F) (k : ℕ) (h : b ∈ Matching.ball σ a k) : reach G.adj (f a) (f b) := by
    induction k generalizing b with
    | zero =>
      simp only [Matching.ball,mem_singleton] at h
      subst b
      exact ⟨0,.here⟩
    | succ k ih =>
      obtain ⟨⟨i,u⟩,hu,rfl⟩ := mem_image.mp h
      have prev := ih u (mem_product.mp hu).2
      cases i with
      | none => exact prev
      | some i =>
        apply G.trans prev
        cases u with
        | inl v => exact G.single (edge (i,v))
        | inr v =>
          apply G.reverse
          apply G.single
          simpa [Matching.move,Matching.endL,Matching.endR] using edge (i,(σ i).symm v)
  let k := 100*(l+1)
  have meet : ¬ Disjoint (Matching.ball σ x k) (Matching.ball σ y k) := by
    intro hd
    have h := card_le_univ (Matching.ball σ x k ∪ Matching.ball σ y k)
    rw [card_union_of_disjoint hd,Fintype.card_sum] at h
    exact (Nat.add_lt_add (Matching.big σ ex size x) (Matching.big σ ex size y)).not_ge h
  generalize k = m at meet
  obtain ⟨z,hx,hy⟩ := not_disjoint_iff.mp meet
  exact G.trans (go x z m hx) (G.reverse (go y z m hy))

def multiple (D : E → Prop) := {a : E × Copies // D a.1 ∨ a.2 = 0}
instance (D : E → Prop) [Fintype E] : Fintype (multiple D) := by unfold multiple; infer_instance

variable (D : E → Prop)
def copies : Network V (multiple D) := ⟨fun i => G.l i.val.1,fun i => G.r i.val.1⟩
def row (e : E) (i : Copies) : multiple D :=
  if h : D e then ⟨(e,i),Or.inl h⟩ else ⟨(e,0),Or.inr rfl⟩

@[simp] theorem key (e : E) (i : Copies) : (row D e i).val.1 = e := by
  by_cases h : D e <;> simp [row,h]

def sheet (w : Lift (multiple D) F) : Network (V × F) (multiple D × F) :=
  ⟨fun i => (G.l i.1.val.1,i.2),fun i => (G.r i.1.val.1,w i.1 i.2)⟩

def perm (w : Lift (multiple D) F) (e : E) (i : Copies) := w (row D e i)

variable (w : Lift (multiple D) F)
theorem sheetEdge (e : E) (i : Copies) (u : F) :
    (G.sheet D w).adj (G.l e,u) (G.r e,perm D w e i u) := by
  simpa [sheet,perm] using (G.sheet D w).link (row D e i,u)

theorem projects (a b : V × F) (h : (G.sheet D w).adj a b) : G.adj a.1 b.1 := by
  obtain ⟨i,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := h
  · exact G.link i.1.val.1
  · exact G.flip _ _ (G.link i.1.val.1)

theorem follow (x : V × F) (y : V) (h : G.adj x.1 y) :
    ∃ z : V × F, z.1 = y ∧ (G.sheet D w).adj x z := by
  obtain ⟨a,u⟩ := x
  change G.adj a y at h
  obtain ⟨e,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := h
  · exact ⟨_,rfl,G.sheetEdge D w e 0 u⟩
  · refine ⟨(G.l e,(perm D w e 0).symm u),rfl,(G.sheet D w).flip _ _ ?_⟩
    simpa using G.sheetEdge D w e 0 ((perm D w e 0).symm u)

theorem sheetReg (base : (G.copies D).Regular) : (G.sheet D w).Regular := by
  obtain ⟨cl,hl⟩ := base.left
  obtain ⟨cr,hr⟩ := base.right
  refine ⟨⟨fun i => cl i.1,?_⟩,⟨fun i => cr i.1,?_⟩,?_,?_⟩
  · rintro ⟨e,x⟩ ⟨f,y⟩ h
    obtain ⟨h,c⟩ := Prod.mk.inj h
    exact Prod.ext (hl (Prod.ext (Prod.mk.inj h).1 c)) (Prod.mk.inj h).2
  · rintro ⟨e,x⟩ ⟨f,y⟩ h
    obtain ⟨h,c⟩ := Prod.mk.inj h
    obtain rfl : e = f := hr (Prod.ext (Prod.mk.inj h).1 c)
    exact Prod.ext rfl ((w e).injective (Prod.mk.inj h).2)
  · rintro ⟨v,x⟩
    obtain ⟨e,h|h⟩ := base.incident v
    · exact ⟨(e,x),Or.inl (Prod.ext h rfl)⟩
    · exact ⟨(e,(w e).symm x),Or.inr (Prod.ext h ((w e).apply_symm_apply _))⟩
  · exact fun i h => base.distinct i.1 (Prod.mk.inj h).1

def attached (v : V) := ∃ e, D e ∧ (G.l e = v ∨ G.r e = v)

def covered := ∀ v, G.attached D v ∨ ∃ y, G.adj v y ∧ G.attached D y

def sides (e : E) : F ⊕ F → V × F := Sum.elim (fun x => (G.l e,x)) (fun x => (G.r e,x))

theorem fiberStep (cov : G.covered D) (v : V) (x y : F) :
    ∃ e, D e ∧ ∃ a b : F ⊕ F,
      ((v,x) = G.sides e a ∨ (G.sheet D w).adj (v,x) (G.sides e a)) ∧
      ((v,y) = G.sides e b ∨ (G.sheet D w).adj (v,y) (G.sides e b)) := by
  have h : ∃ z, (v = z ∨ G.adj v z) ∧ G.attached D z := by
    rcases cov v with h|⟨z,hz,ha⟩
    · exact ⟨v,Or.inl rfl,h⟩
    · exact ⟨z,Or.inr hz,ha⟩
  obtain ⟨z,h,⟨e,de,he⟩⟩ := h
  have liftOne (u : F) : ∃ a : F ⊕ F,
      (v,u) = G.sides e a ∨ (G.sheet D w).adj (v,u) (G.sides e a) := by
    have h' : ∃ t : F, (v,u) = (z,t) ∨ (G.sheet D w).adj (v,u) (z,t) := by
      rcases h with rfl|h
      · exact ⟨u,Or.inl rfl⟩
      · obtain ⟨⟨z',t⟩,hz,ht⟩ := G.follow D w (v,u) z h
        change z' = z at hz
        subst z'
        exact ⟨t,Or.inr ht⟩
    obtain ⟨t,ht⟩ := h'
    rcases he with rfl|rfl
    · exact ⟨inl t,ht⟩
    · exact ⟨inr t,ht⟩
  exact ⟨e,de,(liftOne x).choose,(liftOne y).choose,(liftOne x).choose_spec,(liftOne y).choose_spec⟩

variable [Fintype F] [Nonempty F] {l : ℕ}
theorem connected (base : linked G.adj) (cov : G.covered D)
    (size : Fintype.card F = 2^l) (ex : ∀ e, D e → Matching.expands (perm D w e)) :
    linked (G.sheet D w).adj := by
  apply (G.sheet D w).linkedBy G Prod.fst base (G.follow D w)
  rintro ⟨v,x⟩ ⟨u,y⟩ h
  change v = u at h
  subst u
  obtain ⟨e,de,a,b,hx,hy⟩ := G.fiberStep D w cov v x y
  have mid := (G.sheet D w).bundleReach _ (ex e de) size (G.sides e)
    (fun i => G.sheetEdge D w e i.1 i.2) a b
  have side (c d) (h : c = d ∨ (G.sheet D w).adj c d) : reach (G.sheet D w).adj c d := by
    rcases h with rfl|h
    · exact ⟨0,.here⟩
    · exact (G.sheet D w).single h
  exact (G.sheet D w).trans (side _ _ hx)
    ((G.sheet D w).trans mid ((G.sheet D w).reverse (side _ _ hy)))

theorem sheetBack (cov : G.covered D) (size : Fintype.card F = 2^l) (hl : 1 ≤ l)
    (ex : ∀ e, D e → Matching.expands (perm D w e))
    (p : Paths (G.sheet D w).adj) (r : Paths G.adj) (x y : V × F) :
    p.dist.D x y ≤ r.dist.D x.1 y.1 + 1000*l := by
  apply (G.sheet D w).comparison G Prod.fst p r (G.follow D w) _ x y
  rintro ⟨v,i⟩ ⟨u,j⟩ h
  change v = u at h
  subst u
  obtain ⟨e,de,a,b,hx,hy⟩ := G.fiberStep D w cov v i j
  have mid := Matching.diameter _ (ex e de) size hl p.dist (G.sides e)
    (fun t => p.edge _ _ (G.sheetEdge D w e t.1 t.2)) a b
  have side (c d) (h : c = d ∨ (G.sheet D w).adj c d) : p.dist.D c d ≤ 1 := by
    rcases h with rfl|h
    · rw [p.dist.refl];norm_num
    · exact p.edge _ _ h
  have last := side _ _ hy
  rw [p.dist.symm] at last
  linarith only [mid,side _ _ hx,last,p.dist.tri (v,i) (G.sides e a) (v,j),
    p.dist.tri (G.sides e a) (G.sides e b) (v,j)]
end Network
end Gap
