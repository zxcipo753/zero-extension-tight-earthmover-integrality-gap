module
public import Gap.Fibers
@[expose] public section
noncomputable section
namespace Gap
open Finset Sum
open scoped Classical
namespace Network
variable {V E F : Type} (G : Network V E)

variable [Width]
def internal (i : Seg E) := 0 < i.2.val ∧ i.2.val+1 < width

omit [Width] in
theorem colorCopies (f : E → V) (D : E → Prop) (h : ports f)
    (exclusive : ∀ i j, D i → f i = f j → i = j) :
    ports (fun i : multiple D => f i.val.1) := by
  obtain ⟨c,hc⟩ := h
  refine ⟨fun i => if D i.val.1 then i.val.2 else c i.val.1,?_⟩
  rintro ⟨⟨i,a⟩,hi⟩ ⟨⟨j,b⟩,hj⟩ h
  change (f i,if D i then a else c i) = (f j,if D j then b else c j) at h
  change D i ∨ a = 0 at hi
  change D j ∨ b = 0 at hj
  obtain ⟨he,hc'⟩ := Prod.mk.inj h
  have eq : i = j := by
    by_cases di : D i
    · exact exclusive _ _ di he
    by_cases dj : D j
    · exact (exclusive _ _ dj he.symm).symm
    simp only [ite_eq_right di,ite_eq_right dj] at hc'
    exact hc (Prod.ext he hc')
  subst j
  apply Subtype.ext
  change (i,a) = (i,b)
  by_cases di : D i
  · simp [di] at hc'
    rw [hc']
  · rw [hi.resolve_left di,hj.resolve_left di]

theorem bundledReg (reg : G.Regular) : (G.sub.copies internal).Regular := by
  have b := G.subReg reg
  refine ⟨colorCopies _ _ b.left ?_,colorCopies _ _ b.right ?_,?_,fun i => b.distinct i.val.1⟩
  · rintro ⟨e,j⟩ ⟨f,k⟩ h he
    change G.pt e j.val = G.pt f k.val at he
    change 0 < j.val ∧ _ at h
    have p := congrArg place he
    rw [G.atPos _ _ j.isLt,G.atPos _ _ k.isLt] at p
    exact Prod.ext (G.sameRow h.1 j.isLt (by omega) k.isLt he).1 (Fin.ext p)
  · rintro ⟨e,j⟩ ⟨f,k⟩ h he
    change G.pt e (j.val+1) = G.pt f (k.val+1) at he
    change _ ∧ j.val+1 < width at h
    have p := congrArg place he
    rw [G.atPos _ _ h.2,G.atNext _ _ k.isLt] at p
    have jk : j.val = k.val := by split at p <;> omega
    exact Prod.ext (G.sameRow (by omega) h.2 (by omega) (by omega) he).1 (Fin.ext jk)
  · intro v
    obtain ⟨e,h⟩ := b.incident v
    exact ⟨⟨(e,0),Or.inr rfl⟩,h⟩

theorem attachedPt (e : E) (j : ℕ) (a : 0 < j) (b : j < width) :
    G.sub.attached internal (G.pt e j) := by
  by_cases h : j+1 < width
  · exact ⟨(e,⟨j,b⟩),⟨a,h⟩,Or.inl rfl⟩
  · have := long
    refine ⟨(e,⟨j-1,by omega⟩),⟨show 0 < j-1 by omega,show j-1+1 < width by omega⟩,Or.inr ?_⟩
    change G.pt e (j-1+1) = _
    rw [Nat.sub_add_cancel a]

theorem coverSub (reg : G.Regular) : G.sub.covered internal := by
  have := long
  rintro (v|⟨e,i⟩)
  · right
    obtain ⟨e,h|h⟩ := reg.incident v
    · refine ⟨_,?_,G.attachedPt e 1 (by decide) (by omega)⟩
      simpa [sub,h] using G.sub.link (e,0)
    · refine ⟨_,G.sub.flip _ _ ?_,G.attachedPt e (width-1) (by omega) (by omega)⟩
      have he := G.sub.link (e,⟨width-1,by omega⟩)
      change G.sub.adj (G.pt e (width-1)) (G.pt e (width-1+1)) at he
      rwa [Nat.sub_add_cancel (by omega),endPt,h] at he
  · left
    rw [← G.middle]
    exact G.attachedPt _ _ (by omega) (by omega)

theorem alongPts (e : E) (a b : ℕ) (h : a ≤ b) (hb : b ≤ width) :
    Route G.sub.adj (G.pt e a) (G.pt e b) (b-a) := by
  induction b, h using Nat.le_induction with
  | base => rw [Nat.sub_self]; exact .here
  | succ b h ih =>
    rw [Nat.succ_sub h]
    exact .extend (ih (by omega)) (G.sub.link (e,⟨b,hb⟩))

theorem travelSub (x y : V) {k : ℕ} (h : Route G.adj x y k) :
    Route G.sub.adj (inl x) (inl y) (k*width) := by
  induction h with
  | here => rw [zero_mul]; exact .here
  | extend _ e ih =>
    rw [Nat.succ_mul]
    apply ih.concat
    have go (i : E) : Route G.sub.adj (inl (G.l i)) (inl (G.r i)) width := by
      simpa only [beginPt,endPt,Nat.sub_zero] using G.alongPts i 0 width (Nat.zero_le _) le_rfl
    obtain ⟨i,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := e
    · exact go i
    · exact (go i).rev G.sub.flip

theorem subConnected (p : Paths G.adj) : linked G.sub.adj := by
  have go (x : Node V E) : ∃ y, reach G.sub.adj (inl y) x := by
    cases x with
    | inl v => exact ⟨v,0,.here⟩
    | inr z =>
      obtain ⟨e,j⟩ := z
      have h := G.alongPts e 0 (j.val+1) (by omega) (by omega)
      rw [beginPt,middle] at h
      exact ⟨_,_,h⟩
  intro x y
  obtain ⟨a,ha⟩ := go x
  obtain ⟨b,hb⟩ := go y
  exact G.sub.trans (G.sub.reverse ha) (G.sub.trans ⟨_,G.travelSub _ _ (p.path a b)⟩ hb)

def lo : Node V E → V := Sum.elim id (fun x => G.l x.1)
def hi : Node V E → V := Sum.elim id (fun x => G.r x.1)

theorem rounded (e : E) (j : ℕ) (h : j ≤ width) (w : Fin width) :
    selectEnd (G.lo (G.pt e j)) (G.hi (G.pt e j)) (place (G.pt e j)) w =
      selectEnd (G.l e) (G.r e) j w := by
  rcases h.eq_or_lt with rfl|h
  · simp [selectEnd,lo,place]
  rw [G.atPos e j h]
  by_cases a : j = 0
  · simp [a,selectEnd,lo]
  simp [pt,a,h,lo,hi]

theorem endsClose (r : Paths G.sub.adj) (x : Node V E) (v : V) (hv : v = G.lo x ∨ v = G.hi x) :
    r.len x (inl v) ≤ width := by
  rcases x with x|⟨e,i⟩
  · have eq : v = x := hv.elim id id
    rw [eq,r.zero]; exact Nat.zero_le _
  · rcases hv with rfl|rfl
    · have h := G.alongPts e 0 (i.val+1) (by omega) (by omega)
      rw [beginPt,middle] at h
      exact (r.least _ _ _ (h.rev G.sub.flip)).trans (by omega)
    · have h := G.alongPts e (i.val+1) width (by omega) le_rfl
      rw [endPt,middle] at h
      exact (r.least _ _ _ h).trans (Nat.sub_le _ _)

abbrev Child (V E F : Type) := Node V E × F
abbrev Rows (E : Type) := multiple (internal (E := E))

variable (w : Lift (Rows E) F) (p : Paths G.adj)
  (r : Paths G.sub.adj) (d : Paths (G.sub.sheet internal w).adj)

theorem track (x : Child V E F) (v : Node V E) (k : ℕ) (path : Route G.sub.adj x.1 v k) :
    ∃ z : F, Route (G.sub.sheet internal w).adj x (v,z) k := by
  induction path with
  | here => exact ⟨x.2,.here⟩
  | extend _ e ih =>
    obtain ⟨a,ha⟩ := ih
    obtain ⟨⟨b,t⟩,hb,ht⟩ := G.sub.follow internal w (_,a) _ e
    change b = _ at hb
    subst b
    exact ⟨t,.extend ha ht⟩

def chart {l : ℕ} (back : ∀ x y, d.dist.D x y ≤ r.dist.D x.1 y.1 + 1000*l) :
    Chart d.dist p.dist l width where
  r := (G.sub.sheet internal w).adj
  metric := d.unit
  left x := G.lo x.1
  right x := G.hi x.1
  pos x := place x.1
  unit x := by
    rcases x with ⟨v|⟨e,i⟩,u⟩
    · change p.dist.D v v ≤ _
      rw [p.dist.refl];norm_num
    · exact p.edge _ _ (G.link e)
  segment x y h := by
    have he := G.sub.projects internal w _ _ h
    obtain ⟨⟨e,j⟩,he⟩ := he
    refine ⟨_,_,j.val,j.isLt,p.edge _ _ (G.link e),fun t => ?_⟩
    rcases he with ⟨a,b⟩|⟨a,b⟩
    · rw [← a,← b]
      exact Or.inl ⟨G.rounded e _ j.isLt.le t,G.rounded e _ j.isLt t⟩
    · rw [← a,← b]
      exact Or.inr ⟨G.rounded e _ j.isLt.le t,G.rounded e _ j.isLt t⟩
  corner u x := x.1 = inl u
  close x v h := by
    obtain ⟨z,hz⟩ := G.track w x _ _ (r.path _ (inl v))
    exact ⟨_,rfl,Nat.cast_le.mpr ((d.least _ _ _ hz).trans
      (G.endsClose r x.1 v h))⟩
  lift u v x y hx hy := by
    apply (back x y).trans
    rw [hx,hy]
    apply add_le_add_left
    have h := Nat.cast_le (α := ℝ) |>.mpr (r.least _ _ _ (G.travelSub _ _ (p.path u v)))
    rw [Nat.cast_mul,mul_comm] at h
    exact h
end Network
end Gap
