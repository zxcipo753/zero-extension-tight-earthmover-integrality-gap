module
public import Gap.Realization

@[expose] public section
noncomputable section
namespace Gap
open Finset Sum
open scoped Classical
namespace Network
variable {V E F X : Type} (G : Network V E)

abbrev fixedWidth : Width := ⟨steps,by norm_num [steps]⟩
attribute [local instance] fixedWidth

theorem fixedEnd (i : E) : G.pt i steps = inl (G.r i) := G.endPt i

def arc (x y : V) := ∃ e, G.l e = x ∧ G.r e = y

def lineAt (x y : V) (j : ℕ) : Node V E :=
  if h : G.arc x y then G.pt h.choose j else inl x

def routing (w : Lift (Rows E) F) (x y : V) (j : ℕ) (i : Copies) : Equiv.Perm F :=
  if h : G.arc x y then if hj : j < steps then perm internal w (h.choose,⟨j,hj⟩) i
    else Equiv.refl _ else Equiv.refl _

theorem arcChild (w : Lift (Rows E) F) (x y : V) (h : G.arc x y) (j : ℕ) (hj : j < steps)
    (i : Copies) (u : F) : (G.sub.sheet internal w).arc (G.lineAt x y j,u)
      (G.lineAt x y (j+1),G.routing w x y j i u) := by
  refine ⟨(row internal (h.choose,⟨j,hj⟩) i,u),?_⟩
  simp [lineAt,routing,h,hj,sheet,perm,sub]

theorem cross (w : Lift (Rows E) F) (d : Paths (G.sub.sheet internal w).adj)
    (x y : V) (h : G.arc x y) : ∃ σ : Equiv.Perm F, ∀ i,
      d.dist.D (inl x,i) (inl y,σ i) ≤ q := by
  have go (k : ℕ) (hk : k ≤ steps) : ∃ σ : Equiv.Perm F, ∀ i,
      d.len (inl x,i) (G.lineAt x y k,σ i) ≤ k := by
    induction k with
    | zero =>
      refine ⟨Equiv.refl _,fun i => ?_⟩
      simp [lineAt,h,h.choose_spec.1,d.zero]
    | succ j ih =>
      obtain ⟨σ,hs⟩ := ih (by omega)
      refine ⟨σ.trans (G.routing w x y j 0),fun i => ?_⟩
      obtain ⟨e,he,he'⟩ := G.arcChild w x y h j hk 0 (σ i)
      have step := (G.sub.sheet internal w).link e
      rw [he,he'] at step
      exact (d.least _ _ _ (.extend (d.path (inl x,i) _) step)).trans (Nat.succ_le_succ (hs i))
  obtain ⟨σ,hs⟩ := go steps le_rfl
  refine ⟨σ,fun i => ?_⟩
  rw [← stepsQ]
  have he : G.lineAt x y steps = inl y := by simp [lineAt,h,G.fixedEnd,h.choose_spec.2]
  rw [← he]
  exact Nat.cast_le.mpr (hs i)

variable [Fintype V] [Nonempty V] [Fintype E] [Fintype F] [Nonempty F] {l : ℕ}

structure Passage (G : Network V E) (p : Paths G.adj) (F : Type) [Fintype F] (l : ℕ) where
  w : Lift (Rows E) F
  d : Paths (G.sub.sheet internal w).adj
  ex : ∀ e, internal e → Matching.expands (perm internal w e)
  sp : (G.sub.sheet internal w).localSparse l
  reg : (G.sub.sheet internal w).Regular
  C : Chart d.dist p.dist l
  fixed : ∀ t x i, C.image t (inl x,i) = x
  diam : ∀ x i j, d.dist.D (inl x,i) (inl x,j) ≤ 1000*l
  one : OneLevel d.dist F l
  count : Counts (Fintype.card V) (Fintype.card (Child V E F)) l

omit [Fintype V] [Nonempty V] in
theorem cappedSmall {W : Type} (π : V → W) (h : G.capped π l) : G.localSparse l :=
  fun U hu => h U fun _ => (Nat.pow_le_pow_left (card_filter_le _ _) _).trans hu

theorem passage (p : Paths G.adj) (hl : 1310720000000 ≤ l) (size : Fintype.card F = 2^l)
    (load : UniformLoad F l) (reg : G.Regular) (sp : G.localSparse l) :
    Nonempty (Passage G p F l) := by
  have mult := G.bundledReg reg
  obtain ⟨w,cap,ex⟩ := G.sub.chooseSheet internal size load mult
  have cov := G.coverSub reg
  have conn := G.subConnected p
  let r := shortest G.sub.flip conn
  let Y := G.sub.sheet internal w
  let d := shortest Y.flip (G.sub.connected internal w conn cov size ex)
  have back := G.sub.sheetBack internal w cov size (by omega) ex d r
  have reg' := G.sub.sheetReg internal w mult
  have down (x y : Child V E F) : r.len x.1 y.1 ≤ d.len x y :=
    r.least _ _ _ ((d.path x y).send Prod.fst (G.sub.projects internal w))
  obtain ⟨one⟩ := Y.level G.sub d r Prod.fst l hl size reg' (G.subReg reg) cap
    (G.subSparse sp) down back
  refine ⟨⟨w,d,ex,?_,reg',G.chart w p r d back,?_,?_,one,?_⟩⟩
  · exact Y.cappedSmall _ cap
  · intro t x i; simp [chart,Chart.image,selectEnd,place,lo]
  · intro x i j
    simpa only [r.dist.refl,zero_add] using back (inl x,i) (inl x,j)
  · refine ⟨Fintype.card E,G.edgeCount reg,?_⟩
    rw [Fintype.card_prod,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,size,
      mul_comm (Fintype.card E),show width = steps by rfl]

namespace Passage
variable {G} {p : Paths G.adj} (B : Passage G p F l)
omit [Nonempty V] [Nonempty F] in
theorem lower (x y : V) (i j : F) :
    q * p.dist.D x y ≤ B.d.dist.D (inl x,i) (inl y,j) := by
  simpa only [B.fixed,Law.const,stepsQ] using B.C.contraction (inl x,i) (inl y,j)

omit [Nonempty V] [Nonempty F] in
theorem returnMap : Nonempty (ReturnMap B.C F) := by
  refine ⟨⟨fun x i => (inl x,i), B.fixed, ?_,fun x y ne => ?_⟩⟩
  · intro x y
    have go (z : V) (k : ℕ) (r : Route G.adj x z k) :
        ∃ σ : Equiv.Perm F, ∀ i, B.d.dist.D (inl x,i) (inl z,σ i) ≤ q*k := by
      induction r with
      | here => exact ⟨Equiv.refl _,fun _ => by simp [B.d.dist.refl]⟩
      | @extend u v n _ step ih =>
        obtain ⟨σ,hs⟩ := ih
        have one : ∃ τ : Equiv.Perm F, ∀ i, B.d.dist.D (inl u,i) (inl v,τ i) ≤ q := by
          obtain ⟨a,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := step
          · exact G.cross B.w B.d _ _ ⟨a,rfl,rfl⟩
          · obtain ⟨τ,hτ⟩ := G.cross B.w B.d _ _ ⟨a,rfl,rfl⟩
            refine ⟨τ.symm,fun i => ?_⟩
            have step := hτ (τ.symm i)
            rw [Equiv.apply_symm_apply,B.d.dist.symm] at step
            exact step
        obtain ⟨τ,hτ⟩ := one
        refine ⟨σ.trans τ,fun i => (B.d.dist.tri _ (inl u,σ i) _).trans ?_⟩
        rw [Nat.cast_succ,mul_add,mul_one]
        exact add_le_add (hs i) (hτ (σ i))
    exact go y _ (p.path x y)
  · exact Nat.one_le_cast.mpr (Nat.cast_pos.mp (show (0:ℝ) < p.len x y from p.strict _ _ ne))

def origin (hl : 0 < l) : Origin V (Child V E F) F where
  d := B.d.dist
  strict := B.d.strict
  L := l
  length := Nat.cast_pos.mpr hl
  adj := G.arc
  dist := p.dist.D
  corner x i := (inl x,i)
  injective _ := fun _ _ h => (Prod.mk.inj h).2
  walk := G.cross B.w B.d
  diameter := B.diam
  projection := B.lower

def division [Fintype X] (A : Stage X (Child V E F))
    (adj : A.adj = (G.sub.sheet internal B.w).arc) (dist : A.dist = B.d.dist.D) :
    A.Division V F where
  adj := G.arc
  dist := p.dist.D
  corner x i := (inl x,i)
  layer x y j i := (G.lineAt x y j,i)
  perm := G.routing B.w
  init x y h := by simp [lineAt,h,h.choose_spec.1]
  final x y h := by simp [lineAt,h,G.fixedEnd,h.choose_spec.2]
  child x y h j hj i u := by rw [adj];exact G.arcChild _ _ _ h _ hj i u
  expansion x y h j a b := by
    have hj : j < steps := by omega
    have eq : G.routing B.w x y j = perm internal B.w (h.choose,⟨j,hj⟩) := by
      funext i; simp [routing,h,hj]
    rw [eq]
    exact B.ex _ ⟨a,b⟩
  projection x y i j := by rw [dist];exact B.lower x y i j
end Passage

structure Realized (G : Network V E) (p : Paths G.adj) (F : Type) [Fintype F] [Nonempty F]
    (l n : ℕ) where
  X : Type
  T : Type
  [fx : Fintype X]
  [ft : Fintype T]
  [nt : Nonempty T]
  O : Origin X T F
  scale : O.L = l
  A : Stage X V
  adj : A.adj = G.arc
  cons : Construction O l n A p.dist

attribute [instance] Realized.fx Realized.ft Realized.nt

theorem buildDown (hl : 1310720000000 ≤ l) (size : Fintype.card F = 2^l)
    (load : UniformLoad F l) (n : ℕ) (p : Paths G.adj) (reg : G.Regular)
    (sp : G.localSparse l) : Nonempty (Realized G p F l n) := by
  induction n generalizing V E with
  | zero =>
    obtain ⟨B⟩ := G.passage p hl size load reg sp
    exact ⟨⟨V,Child V E F,B.origin (by omega),rfl,Stage.start G.arc p.dist.D,rfl,
      .start p.dist rfl B.C B.returnMap B.one B.count⟩⟩
  | succ n ih =>
    obtain ⟨B⟩ := G.passage p hl size load reg sp
    obtain ⟨R⟩ := ih _ B.d B.reg B.sp
    let D := B.division R.A R.adj R.cons.metric
    have ret : ∃ c : Chart B.d.dist p.dist R.O.L, Nonempty (ReturnMap c F) := by
      rw [R.scale]; exact ⟨B.C,B.returnMap⟩
    obtain ⟨c,hc⟩ := ret
    refine ⟨⟨R.X,R.T,R.O,R.scale,D.up,rfl,.extend R.cons D p.dist rfl c hc ?_ B.count⟩⟩
    · rw [R.scale];exact B.one

theorem realize [Nontrivial F] (hl : 1310720000000 ≤ l) (size : Fintype.card F = 2^l)
    (load : UniformLoad F l) : Nonempty (Geometry l) := by
  obtain ⟨σ,ex,sp⟩ := chooseTop size load
  let Y := top σ
  have conn : linked Y.adj := Y.bundleReach σ ex size id (fun e => Y.link e)
  let p := shortest Y.flip conn
  obtain ⟨R⟩ := Y.buildDown hl size load (height l) p (topRegular σ) sp
  refine ⟨⟨R.X,R.T,F,size,R.O,R.scale,R.A,p.dist,R.cons,σ,ex,?_,?_,?_⟩⟩
  · intro e;rw [R.adj];exact ⟨e,rfl,rfl⟩
  · exact fun i => p.edge _ _ (Y.link i)
  · exact fun x y => ⟨_,(p.path x y).send id (topMove σ),rfl⟩
end Network

theorem fromLoad (N : ℕ) (h : ∀ l ≥ N, UniformLoad (Fin (2^l)) l) :
    ∃ c : ℝ, 0 < c ∧ ∃ k₀ : ℕ, ∀ k ≥ k₀,
      (∃ A : Example, Fintype.card A.T = k ∧ A.ratios (c * rateTwo k)) ∧
      (∃ A : Example, A.excludes k ∧ A.ratios (c * rateTwo k)) := by
  apply geometricComparison (max N 1310720000000)
  intro l hl
  have b : 1 < 2^l := one_lt_pow₀ (by decide) (by omega)
  have : Nontrivial (Fin (2^l)) := Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_fin];exact b)
  exact Network.realize (by omega) (Fintype.card_fin _) (h l (by omega))
end Gap
