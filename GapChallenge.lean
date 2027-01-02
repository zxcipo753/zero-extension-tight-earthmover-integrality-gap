module
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Nat.Find
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.Compact
@[expose] public section
noncomputable section   namespace Gap   open Finset
section   variable {T U : Type} [Fintype T] [Fintype U]   /-- Probability masses on a finite type. -/ structure Law (T : Type) [Fintype T] where
  w : T → ℝ
  pos : ∀ x, 0 ≤ w x
  total : ∑ x, w x = 1   namespace Law
def avg (p : Law T) (f : T → ℝ) := ∑ x, p.w x * f x   variable (p : Law T) (f g : T → ℝ)
theorem mono {f g : T → ℝ} (h : ∀ x, f x ≤ g x) : p.avg f ≤ p.avg g := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (p.pos i)
@[simp] theorem const (a : ℝ) : p.avg (fun _ => a) = a := by rw [avg, ← sum_mul, p.total, one_mul]
theorem lower {f : T → ℝ} {a : ℝ} (h : ∀ x, a ≤ f x) : a ≤ p.avg f := (p.const a).symm.trans_le (p.mono h)
theorem sums (k : T → U → ℝ) : p.avg (fun x => ∑ y, k x y) = ∑ y, p.avg fun x => k x y := by
  unfold avg
  exact (sum_congr rfl fun _ _ => by rw [mul_sum]).trans sum_comm
def bind (k : T → Law U) : Law U where
  w y := p.avg fun x => (k x).w y
  pos y := p.lower fun _ => Law.pos _ y
  total := by rw [← sums]; exact (congrArg p.avg (funext fun x => (k x).total)).trans (p.const 1)
def mid (q : Law T) : Law T where
  w x := (p.w x + q.w x) / 2
  pos x := by have := p.pos x; have := q.pos x; positivity
  total := by rw [← sum_div, sum_add_distrib, p.total, q.total]; norm_num
open Classical in def atom (t : T) : Law T where
  w x := if t = x then 1 else 0
  pos x := by split; exact zero_le_one; exact le_rfl
  total := by rw [Finset.sum_ite_eq, ite_eq_left (mem_univ t)]
def uniform (T : Type) [Fintype T] [Nonempty T] : Law T where
  w _ := 1 / Fintype.card T
  pos _ := by positivity
  total := by
    have h : (0 : ℝ) < Fintype.card T := by exact_mod_cast Fintype.card_pos
    rw [sum_const, card_univ, nsmul_eq_mul, mul_one_div, div_self h.ne']   end Law
/-- Pseudometrics. Terminal metrics also require strict positivity off the diagonal. -/ structure Distance (T : Type) where
  D : T → T → ℝ
  refl : ∀ x, D x x = 0
  symm : ∀ x y, D x y = D y x
  tri : ∀ x y z, D x z ≤ D x y + D y z   namespace Distance   variable (d : Distance T) [Nonempty T]
def F (p : Law T) := univ.inf' univ_nonempty (fun z => p.avg fun x => d.D x z)   end Distance   end   open scoped Classical
section   variable {V : Type} [Fintype V]   def bit (P : Prop) : ℝ := if P then 1 else 0   def variation (p : Law V) (f : V → ℝ) := p.avg fun x => p.avg fun y => |f x - f y|   end
abbrev Lift (B F : Type) := B → Equiv.Perm F   def a : ℝ := 1 / 40960000000   def q : ℝ := 100 * 4013 * 40960000000   def fee : ℝ := a / (100 * q)
section   variable {V Ω : Type} [Fintype Ω]   /-- At each sample, equal labels mean membership in the same part. -/ structure Partition (V Ω : Type) [Fintype Ω] where
  law : Law Ω
  part : Ω → V → V
def Partition.sep (P : Partition V Ω) (x y : V) := P.law.avg fun w => bit (P.part w x ≠ P.part w y)   end
section   variable {T : Type} [Fintype T]   /-- A coupling with both marginals specified by expectations. -/ structure Plan (p r : Law T) where
  joint : Law (T × T)
  fst : ∀ f, joint.avg (fun xy => f xy.1) = p.avg f
  snd : ∀ f, joint.avg (fun xy => f xy.2) = r.avg f   namespace Plan   variable {p r : Law T}
def price (π : Plan p r) (d : Distance T) := π.joint.avg fun xy => d.D xy.1 xy.2   def W (d : Distance T) (p r : Law T) := sInf (Set.range fun π : Plan p r => π.price d)   end Plan   end
section   variable {T E : Type} [Fintype T] [Fintype E]   structure Edge (T : Type) [Fintype T] where
  left : Law T
  right : Law T
  cost : (T → T → ℝ) → ℝ   def Edge.law (u : Edge T) := u.left.mid u.right   structure Segment (T E : Type) [Fintype T] [Fintype E] where
  p : Law E
  child : E → Edge T   namespace Segment   variable (R : Segment T E)
def load (k : T → T → ℝ) := R.p.avg fun i => (R.child i).cost k   end Segment   variable [Nonempty T] (d : Distance T)
def loss (s : ℝ) (u : Edge T) := bit (d.F u.law < a*s)   def expense (b s : ℝ) (u : Edge T) := bit (b*s < u.cost d.D)
namespace Segment   variable (R : Segment T E)   def rate (f : Edge T → ℝ) := R.p.avg fun i => f (R.child i)   end Segment   end
open Sum   section   variable {T X : Type} [Fintype T] [Fintype X] [Nonempty T]   structure Instance (X T : Type) [Fintype X] [Fintype T] where
  d : Distance T
  strict : ∀ x y, x ≠ y → 0 < d.D x y
  edges : Law (X × X)
  pins : Law (X × T)
  L : ℝ
  length : 0 < L   namespace Instance   variable (G : Instance X T)
def integral (f : X → T) := G.edges.avg (fun e => G.d.D (f e.1) (f e.2)) + G.pins.avg (fun e => G.d.D (f e.1) e.2) / G.L
def earth (μ : X → Law T) := G.edges.avg (fun e => Plan.W G.d (μ e.1) (μ e.2)) + G.pins.avg (fun e => Plan.W G.d (μ e.1) (Law.atom e.2)) / G.L
def feasible := {m : Distance (X ⊕ T) // ∀ x y, m.D (inr x) (inr y) = G.d.D x y}
def metric (m : G.feasible) := G.edges.avg (fun e => m.val.D (inl e.1) (inl e.2)) + G.pins.avg (fun e => m.val.D (inl e.1) (inr e.2)) / G.L
def I := sInf (Set.range G.integral)   def E := sInf (Set.range G.earth)   def P := sInf (Set.range G.metric)   end Instance   end   structure Example where
  X : Type
  T : Type
  [fx : Fintype X] [ft : Fintype T] [nt : Nonempty T] G : Instance X T   attribute [instance] Example.fx Example.ft Example.nt
def Example.ratios (A : Example) (b : ℝ) := 0 < A.G.P ∧ 0 < A.G.E ∧ b ≤ A.G.I/A.G.E ∧ b ≤ A.G.I/A.G.P
section   variable {V B F : Type} [Fintype V] [Fintype B] [Fintype F]   /-- Edge indices distinguish parallel edges. -/ structure Base (V B : Type) where
  src : B → V
  dst : B → V
  designated : Finset B → Prop
  size : ∀ D, designated D → D.card = 100
  parallel : ∀ D, designated D → ∀ b ∈ D, ∀ c ∈ D, src b = src c ∧ dst b = dst c   namespace Base   variable (G : Base V B)
def first (e : B × F) := (G.src e.1,e.2)   def last (w : Lift B F) (e : B × F) := (G.dst e.1,w e.1 e.2)
def cap (U : Finset (V × F)) := ∀ v : V, (U.filter fun x => x.1 = v).card ^ 10 ≤ Fintype.card F ^ 9
def induced (w : Lift B F) (U : Finset (V × F)) := univ.filter fun e => G.first e ∈ U ∧ G.last w e ∈ U
def cutSize (w : Lift B F) (D : Finset B) (X Y : Finset F) := ∑ b ∈ D, ∑ x : F, if (x ∈ X ↔ w b x ∈ Y) then (0 : ℕ) else 1   end Base   end
section   variable {Y X T : Type}   /-- Simple support graph for the two minor restrictions. -/ structure Graph (Y : Type) where
  adj : Y → Y → Prop
  symm : ∀ x y, adj x y → adj y x
  loopless : ∀ x, ¬ adj x x   namespace Graph   variable (g : Graph Y)
def cliqueMinor (r : ℕ) : Prop := ∃ S : Fin r → Set Y, (∀ i, (S i).Nonempty) ∧ (∀ i j, i ≠ j → Disjoint (S i) (S j)) ∧
    (∀ i, ∀ x ∈ S i, ∀ y ∈ S i, Relation.ReflTransGen (fun u v => u ∈ S i ∧ v ∈ S i ∧ g.adj u v) x y) ∧ ∀ i j, i ≠ j → ∃ x ∈ S i, ∃ y ∈ S j, g.adj x y
inductive Walk (w : Y → Y → ℝ) (x : Y) : Y → ℝ → Prop | nil : Walk w x x 0 | snoc {y z : Y} {b : ℝ} : Walk w x y b → g.adj y z → Walk w x z (b + w y z)
def realizes (d : Distance Y) : Prop := (∀ x y, g.adj x y → 0 < d.D x y) ∧ ∀ x y, IsLeast {b | g.Walk d.D x y b} (d.D x y)   end Graph   variable [Fintype X] [Fintype T]
def Instance.weight (G : Instance X T) : X ⊕ T → X ⊕ T → ℝ | inl x, inl y => G.edges.w (x,y) + G.edges.w (y,x) | inl x, inr t | inr t, inl x => G.pins.w (x,t) / G.L | inr _, inr _ => 0
def Instance.support (G : Instance X T) : Graph (X ⊕ T) where
  adj x y := x ≠ y ∧ 0 < G.weight x y
  symm x y h := by
    refine ⟨Ne.symm h.1,?_⟩
    have : G.weight y x = G.weight x y := by cases x <;> cases y; exact add_comm _ _; rfl; rfl; rfl
    exact this.symm ▸ h.2
  loopless _ h := h.1 rfl
def Example.excludes (A : Example) (r : ℕ) : Prop := ¬A.G.support.cliqueMinor r ∧ ∃ g : Graph A.T, g.realizes A.G.d ∧ ¬g.cliqueMinor r   end
open Real in def logTwo (x : ℝ) := log x / log ((2 : ℕ) : ℝ)   def rateTwo (k : ℕ) := logTwo k / logTwo (logTwo k)
namespace Matching   variable {F I : Type} [Fintype F] [Fintype I] (σ : I → Equiv.Perm F)   def endL (e : I × F) : F ⊕ F := inl e.2   def endR (e : I × F) : F ⊕ F := inr (σ e.1 e.2)
def expands : Prop := ∀ X Y : Finset F, X.card + Y.card ≤ Fintype.card F → X.card + Y.card ≤ ∑ i, ∑ x, if (x ∈ X ↔ σ i x ∈ Y) then (0:ℕ) else 1   end Matching
abbrev Copies := Fin 100   def steps : ℕ := 100 * 4013 * 40960000000   instance : NeZero steps := ⟨by norm_num [steps]⟩
section   variable {X T Y Z F Ω : Type} [Fintype X] [Fintype T] [Fintype F] [Nonempty F]   structure Stage (X Y : Type) [Fintype X] where
  adj : Y → Y → Prop
  dist : Y → Y → ℝ
  vertex : Y → Law X
  pair : Y → Y → Law (X × X)   namespace Stage   variable (A : Stage X Y) (f : X → T) (n : ℕ)
def start (R : X → X → Prop) (d : X → X → ℝ) : Stage X X := ⟨R,d,Law.atom,fun x y => Law.atom (x,y)⟩   def label (y : Y) := (A.vertex y).bind (fun x => Law.atom (f x))
def edge (x y : Y) : Edge T := ⟨A.label f x,A.label f y,fun k => q^n * (A.pair x y).avg (fun e => k (f e.1) (f e.2))⟩   structure Division (Z F : Type) [Fintype F] where
  adj : Z → Z → Prop
  dist : Z → Z → ℝ
  corner : Z → F → Y
  layer : Z → Z → ℕ → F → Y
  perm : Z → Z → ℕ → Copies → Equiv.Perm F
  init : ∀ x y, adj x y → layer x y 0 = corner x
  final : ∀ x y, adj x y → layer x y steps = corner y
  child : ∀ x y, adj x y → ∀ j < steps, ∀ i u, A.adj (layer x y j u) (layer x y (j+1) (perm x y j i u))
  expansion : ∀ x y, adj x y → ∀ j, 0 < j → j+1 < steps → Matching.expands (perm x y j)
  projection : ∀ x y i j, q * dist x y ≤ A.dist (corner x i) (corner y j)   namespace Division   variable {A} (D : A.Division Z F) (x y : Z)
def left (j : ℕ) (e : Copies × F) := D.layer x y j e.2   def right (j : ℕ) (e : Copies × F) := D.layer x y (j+1) (D.perm x y j e.1 e.2)   def up : Stage X Z where
  adj := D.adj
  dist := D.dist
  vertex z := (Law.uniform F).bind (fun i => A.vertex (D.corner z i))
  pair z w := (Law.uniform (Fin steps)).bind fun j => (Law.uniform (Copies × F)).bind fun e => A.pair (D.left z w j e) (D.right z w j e)
def row (j : ℕ) : Segment T (Copies × F) := ⟨Law.uniform _, fun e => A.edge f n (D.left x y j e) (D.right x y j e)⟩   end Division
inductive Chain (F : Type) [Fintype F] [Nonempty F] (R : X → X → Prop) (d : X → X → ℝ) : {Y : Type} → ℕ → Stage X Y → Prop | base : Chain F R d 0 (start R d)
  | more {Y Z : Type} {n : ℕ} {A : Stage X Y} (prev : Chain F R d n A) (D : A.Division Z F) : Chain F R d (n+1) D.up   end Stage   end
/-- The finest graph and its terminal fibers. -/ structure Origin (X T F : Type) [Fintype T] where
  d : Distance T
  strict : ∀ x y, x ≠ y → 0 < d.D x y
  L : ℝ
  length : 0 < L
  adj : X → X → Prop
  dist : X → X → ℝ
  corner : X → F → T
  injective : ∀ x, Function.Injective (corner x)
  walk : ∀ x y, adj x y → ∃ σ : Equiv.Perm F, ∀ i, d.D (corner x i) (corner y (σ i)) ≤ q
  diameter : ∀ x i j, d.D (corner x i) (corner x j) ≤ ((1000 : ℕ) : ℝ) * L
  projection : ∀ x y i j, q * dist x y ≤ d.D (corner x i) (corner y j)   namespace Matching   variable {F : Type} (σ : Copies → Equiv.Perm F)
def move : Option Copies → F ⊕ F → F ⊕ F | none, x => x | some i, inl x => inr (σ i x) | some i, inr x => inl ((σ i).symm x)   end Matching
section   variable {T U : Type}   inductive Route (r : T → T → Prop) (x : T) : T → ℕ → Prop | here : Route r x x 0 | extend {y z n} : Route r x y n → r y z → Route r x z (n+1)
def unitMetric (d : Distance T) (r : T → T → Prop) := ∀ x y, ∃ n, Route r x y n ∧ d.D x y = n   def selectEnd {m : ℕ} (x y : U) (j : ℕ) (w : Fin m) := if w.val < j then y else x
/-- Project a subdivided edge using one common threshold. -/ structure Chart (d : Distance T) (e : Distance U) (L : ℝ) (m : ℕ := steps) where
  r : T → T → Prop
  metric : unitMetric d r
  left : T → U
  right : T → U
  pos : T → ℕ
  unit : ∀ x, e.D (left x) (right x) ≤ 1
  segment : ∀ x y, r x y → ∃ u v j, j < m ∧ e.D u v ≤ 1 ∧ ∀ w : Fin m, (selectEnd (left x) (right x) (pos x) w = selectEnd u v j w ∧
      selectEnd (left y) (right y) (pos y) w = selectEnd u v (j+1) w) ∨ (selectEnd (left y) (right y) (pos y) w = selectEnd u v j w ∧
      selectEnd (left x) (right x) (pos x) w = selectEnd u v (j+1) w)
  corner : U → T → Prop
  close : ∀ x u, u = left x ∨ u = right x → ∃ t, corner u t ∧ d.D x t ≤ (m:ℝ)
  lift : ∀ u v x y, corner u x → corner v y → d.D x y ≤ (m:ℝ) * e.D u v + 1000 * L   namespace Chart   variable {d : Distance T} {e : Distance U} {L : ℝ} {m : ℕ} (C : Chart d e L m)
def image (w : Fin m) (x : T) := selectEnd (C.left x) (C.right x) (C.pos x) w   end Chart   end
theorem heightExists (l : ℕ) : ∃ n : ℕ, (l : ℝ) ≤ q^n := by
  obtain ⟨n,h⟩ := pow_unbounded_of_one_lt (l : ℝ) (by norm_num [q] : 1 < q)
  exact ⟨n,h.le⟩
def height (l : ℕ) := Nat.find (heightExists l)
section   variable {T U : Type} {d : Distance T} {e : Distance U} {L : ℝ}   def Spaced (e : Distance U) := ∀ x y, x ≠ y → 1 ≤ e.D x y   structure ReturnMap (C : Chart d e L) (F : Type) where
  point : U → F → T
  fixed : ∀ w x i, C.image w (point x i) = x
  perm : ∀ x y, ∃ σ : Equiv.Perm F, ∀ i, d.D (point x i) (point y (σ i)) ≤ q*e.D x y
  spaced : Spaced e   end
section   variable {X T F Y Z : Type} [Fintype X] [Fintype T] [Fintype F] [Nonempty F]   structure OneLevel (e : Distance Y) (F : Type) (L : ℝ) where
  Ω : Type
  [fo : Fintype Ω] sets : ((F ⊕ F) → Y) → Partition (F ⊕ F) Ω
  sd : ∀ f w x y, (sets f).part w x = (sets f).part w y → e.D (f x) (f y) ≤ 1002*L
  ss : ∀ f x y, L * (sets f).sep x y ≤ 40960 * e.D (f x) (f y)
  balls : Y → Partition Y Ω
  bd : ∀ t w x y, e.D x t ≤ 32*(a*L)+3 → e.D y t ≤ 32*(a*L)+3 → (balls t).part w x = (balls t).part w y → e.D x y ≤ a*L/8
  bs : ∀ t x y, e.D x t ≤ 32*(a*L)+3 → e.D y t ≤ 32*(a*L)+3 → (a*L) * (balls t).sep x y ≤ 40960 * e.D x y
attribute [instance] OneLevel.fo   def Counts (v w l : ℕ) := ∃ m ≤ 100*v, w = (v + (steps-1)*m) * 2^l
inductive Construction (O : Origin X T F) (l : ℕ) : {Y : Type} → [Fintype Y] → ℕ → Stage X Y → Distance Y → Prop
  | start (e : Distance X) (de : O.dist = e.D) (c : Chart O.d e O.L) (ret : Nonempty (ReturnMap c F)) (one : OneLevel O.d F O.L)
      (count : Counts (Fintype.card X) (Fintype.card T) l) : Construction O l 0 (Stage.start O.adj O.dist) e
  | extend {Y Z : Type} [Fintype Y] [Fintype Z] {n : ℕ} {A : Stage X Y} {e : Distance Y} (prev : Construction O l n A e) (D : A.Division Z F) (g : Distance Z)
      (de : D.dist = g.D) (c : Chart e g O.L) (ret : Nonempty (ReturnMap c F)) (one : OneLevel e F O.L)
      (count : Counts (Fintype.card Z) (Fintype.card Y) l) : Construction O l (n+1) D.up g
/-- The full construction together with its expanding top bundle. -/ structure Geometry (l : ℕ) where
  X : Type
  T : Type
  F : Type
  [fx : Fintype X] [ft : Fintype T] [ff : Fintype F] [nt : Nonempty T] [nf : Nontrivial F] fiber : Fintype.card F = 2^l
  O : Origin X T F
  scale : O.L = l
  A : Stage X (F ⊕ F)
  e : Distance (F ⊕ F)
  construction : Construction O l (height l) A e
  σ : Copies → Equiv.Perm F
  expansion : Matching.expands σ
  top : ∀ i, A.adj (Matching.endL i) (Matching.endR σ i)
  edgeLength : ∀ i, e.D (Matching.endL i) (Matching.endR σ i) ≤ 1
  paths : unitMetric e (fun x y => ∃ i, Matching.move σ (some i) x = y)   attribute [instance] Geometry.fx Geometry.ft Geometry.ff Geometry.nt Geometry.nf   end
/-- A graph with individually indexed edges. -/ structure Network (V E : Type) where
  l : E → V
  r : E → V   namespace Network   variable {V E : Type} (G : Network V E)
def inside (s : Finset E) (U : Finset V) := s.filter (fun e => G.l e ∈ U ∧ G.r e ∈ U)   def adj (x y : V) := ∃ i, (G.l i = x ∧ G.r i = y) ∨ (G.l i = y ∧ G.r i = x)   end Network
section   variable {V E W H : Type} {r : V → V → Prop} {x y z : V} {m n : ℕ}
theorem Route.concat (a : Route r x y m) (b : Route r y z n) : Route r x z (m+n) := by induction b with | here => exact a | extend _ h ih => exact .extend ih h
/-- Both a shortest route and its minimality. -/ structure Paths (r : V → V → Prop) where
  len : V → V → ℕ
  path : ∀ a b, Route r a b (len a b)
  least : ∀ a b k, Route r a b k → len a b ≤ k
  sym : ∀ a b, len a b = len b a   namespace Paths   variable (p : Paths r)   theorem zero (a : V) : p.len a a = 0 := Nat.eq_zero_of_le_zero (p.least a a 0 .here)
theorem triangle (a b c : V) : p.len a c ≤ p.len a b + p.len b c := p.least _ _ _ ((p.path a b).concat (p.path b c))   def dist : Distance V where
  D a b := p.len a b
  refl a := by rw [p.zero,Nat.cast_zero]
  symm a b := by rw [p.sym]
  tri a b c := by exact_mod_cast p.triangle a b c   end Paths   namespace Network   variable (G : Network V E) [Fintype V] [Fintype E]
def thin (l : ℕ) (U : Finset V) := l * (G.inside univ U).card ≤ (l+4096)*(U.card-1)   def localSparse (l : ℕ) := ∀ U : Finset V, U.card^10 ≤ (2^l)^9 → G.thin l U   end Network   end
namespace Network   section   variable {V E W : Type} [Fintype E] (G : Network V E)
def capped (π : V → W) (l : ℕ) := ∀ U : Finset V, (∀ w, (U.filter fun v => π v = w).card^10 ≤ (2^l)^9) → G.thin l U   end   variable {V E : Type} (G : Network V E)   structure Width where
  n : ℕ
  minLength : 4 ≤ n   attribute [class] Width   def width [h : Width] := h.n   variable [Width]
abbrev Node (V E : Type) := V ⊕ E × Fin (width-1)   abbrev Seg (E : Type) := E × Fin width
def pt (e : E) (j : ℕ) : Node V E := if hz : j = 0 then inl (G.l e) else if h : j < width then inr (e,⟨j-1,Nat.sub_lt_sub_right (Nat.succ_le_of_lt (Nat.pos_of_ne_zero hz)) h⟩) else inl (G.r e)
def sub : Network (Node V E) (Seg E) := ⟨fun i => G.pt i.1 i.2.val,fun i => G.pt i.1 (i.2.val+1)⟩   end Network   namespace Network   variable {V E F : Type} (G : Network V E)
def multiple (D : E → Prop) := {a : E × Copies // D a.1 ∨ a.2 = 0}   instance (D : E → Prop) [Fintype E] : Fintype (multiple D) := by unfold multiple; infer_instance
variable (D : E → Prop)   def row (e : E) (i : Copies) : multiple D := if h : D e then ⟨(e,i),Or.inl h⟩ else ⟨(e,0),Or.inr rfl⟩
def sheet (w : Lift (multiple D) F) : Network (V × F) (multiple D × F) := ⟨fun i => (G.l i.1.val.1,i.2),fun i => (G.r i.1.val.1,w i.1 i.2)⟩
def perm (w : Lift (multiple D) F) (e : E) (i : Copies) := w (row D e i)   variable [Width]   def internal (i : Seg E) := 0 < i.2.val ∧ i.2.val+1 < width
abbrev Rows (E : Type) := multiple (internal (E := E))   end Network   section   variable {V E F : Type} [Fintype V] [Fintype E] [Fintype F]
namespace Base   variable (B : Base V E)   structure Admissible : Prop where
  loopless : ∀ i, B.src i ≠ B.dst i
  degree : ∀ v, (univ.filter fun i => B.src i = v ∨ B.dst i = v).card ≤ 200
  separate : ∀ D D', B.designated D → B.designated D' → ∀ i ∈ D, i ∈ D' → D = D'
def Simple (w : Lift E F) := (∀ i, B.first i ≠ B.last w i) ∧ ∀ i j, ((B.first i = B.first j ∧ B.last w i = B.last w j) ∨ (B.first i = B.last w j ∧ B.last w i = B.first j)) → i = j   end Base
namespace Network   def top (σ : Copies → Equiv.Perm F) : Network (F ⊕ F) (Copies × F) := ⟨Matching.endL,Matching.endR σ⟩   end Network   end
namespace Network   variable {V E F U : Type} [Fintype V] [Nonempty V] [Fintype E] [Fintype F] [Nonempty F] [Width] {l n j : ℕ}
inductive History (F : Type) [Fintype F] (l : ℕ) : {V E : Type} → [Fintype V] → [Nonempty V] → [Fintype E] → ℕ → (G : Network V E) → Paths G.adj → Prop
  | root [Nonempty F] (σ : Copies → Equiv.Perm F) (ex : Matching.expands σ) (sp : (top σ).localSparse l) (p : Paths (top σ).adj) : History F l 0 (top σ) p
  | next [Nonempty F] {V E : Type} [Fintype V] [Nonempty V] [Fintype E] {n : ℕ} {G : Network V E} {p : Paths G.adj} (prev : History F l n G p)
      (w : Lift (Rows E) F) (cap : (G.sub.sheet internal w).capped Prod.fst l) (ex : ∀ e, internal e → Matching.expands (perm internal w e))
      (d : Paths (G.sub.sheet internal w).adj) : History F l (n+1) (G.sub.sheet internal w) d   structure OnSubset (d : Distance V) (S : Finset V) (s : ℝ) where
  Ω : Type
  [fo : Fintype Ω] P : Partition S Ω
  diam : ∀ w x y, P.part w x = P.part w y → d.D x.val y.val ≤ ((4010 : ℕ) : ℝ)*s
  sep : ∀ x y, s * P.sep x y ≤ ((40960 : ℕ) : ℝ) * d.D x.val y.val   end Network   namespace Geometry   variable {l n : ℕ} (G : Geometry l)
def root (f : G.X → G.T) : Segment G.T (Copies × G.F) := ⟨Law.uniform _,fun e => G.A.edge f (height l) (Matching.endL e) (Matching.endR G.σ e)⟩   end Geometry
section   variable {T : Type}   def Aspect (D : Distance T) (R : ℝ) := ∃ r : ℝ, 0 < r ∧ (∀ x y, x ≠ y → r ≤ D.D x y) ∧ ∀ x y, D.D x y ≤ r*R   end   structure Problem where
  X : Type
  T : Type
  J : Type
  [fx : Fintype X] [ft : Fintype T] [fj : Fintype J] [nt : Nonempty T] d : Distance T
  strict : ∀ x y, x ≠ y → 0 < d.D x y
  left : J → X ⊕ T
  right : J → X ⊕ T
  w : J → ℝ
  pos : ∀ j, 0 ≤ w j   attribute [instance] Problem.fx Problem.ft Problem.fj Problem.nt   namespace Problem   variable (A : Problem)
def cost (b : A.X ⊕ A.T → A.X ⊕ A.T → ℝ) := ∑ j, A.w j * b (A.left j) (A.right j)
def integral (f : A.X → A.T) :=
  let l := Sum.elim f id
  A.cost fun x y => A.d.D (l x) (l y)
def earth (μ : A.X → Law A.T) :=
  let l := Sum.elim μ Law.atom
  A.cost fun x y => Plan.W A.d (l x) (l y)
def feasible := {m : Distance (A.X ⊕ A.T) // ∀ x y, m.D (inr x) (inr y) = A.d.D x y}   def metric (m : A.feasible) := A.cost m.val.D
def I := sInf (Set.range A.integral)   def E := sInf (Set.range A.earth)   def P := sInf (Set.range A.metric)   end Problem   open Real
def admissible (k : ℕ) (R : ℝ) (A : Problem) := Fintype.card A.T = k ∧ Aspect A.d R
def joint (c : ℝ) (k : ℕ) (R : ℝ) (A : Problem) := admissible k R A ∧ 0 < A.P ∧ 0 < A.E ∧ c * min (rateTwo k) (√R) ≤ A.I/A.E ∧ c * min (rateTwo k) R ≤ A.I/A.P
def earthRatios (k : ℕ) (R : ℝ) := {v : ℝ | ∃ A : Problem, admissible k R A ∧ 0 < A.E ∧ A.I/A.E = v}
def metricRatios (k : ℕ) (R : ℝ) := {v : ℝ | ∃ A : Problem, admissible k R A ∧ 0 < A.P ∧ A.I/A.P = v}
def gammaE (k : ℕ) (R : ℝ) := sSup (earthRatios k R)   def gammaP (k : ℕ) (R : ℝ) := sSup (metricRatios k R)
/-! Theorems 1 and 8, then Lemmas 2–7. The two conclusions of edgeBounds cover Lemmas 5 and 6. -/
theorem gap : ∃ c : ℝ, 0 < c ∧ ∃ k₀ : ℕ, ∀ k ≥ k₀,
      (∃ A : Example, Fintype.card A.T = k ∧ A.ratios (c * rateTwo k)) ∧ (∃ A : Example, A.excludes k ∧ A.ratios (c * rateTwo k)) := by sorry
theorem aspect : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ k : ℕ, 4 ≤ k → ∀ R : ℝ, 1 ≤ R → (∃ A : Problem, joint c k R A) ∧
      c * min (rateTwo k) (√R) ≤ gammaE k R ∧ gammaE k R ≤ C * min (rateTwo k) (√R) ∧ c * min (rateTwo k) R ≤ gammaP k R ∧ gammaP k R ≤ C * min (rateTwo k) R := by sorry
namespace Base   variable {V E F : Type} [Fintype E] [Fintype F] [Nonempty F] (B : Base V E) (l : ℕ)
theorem uniformLift (ok : B.Admissible) (hl : 10000 ≤ l) (size : Fintype.card F = 2^l) : ∃ w : Lift E F, B.Simple w ∧
      (∀ U : Finset (V × F), 2 ≤ U.card → cap U → l*(B.induced w U).card ≤ (l+4096)*(U.card-1)) ∧
      ∀ D, ∀ X Y : Finset F, B.designated D → X.card + Y.card ≤ Fintype.card F → X.card + Y.card ≤ cutSize w D X Y := by sorry
end Base   namespace Network   variable {V E F U : Type} [Fintype V] [Nonempty V] [Fintype E] [Fintype F] [Nonempty F] [Width] {l n j : ℕ}
variable {G : Network V E} {p : Paths G.adj}
omit [Nonempty F] in
theorem sets (h : History F l n G p) (size : Fintype.card F = 2^l) (hl : 1310720000000 ≤ l) (j : ℕ) (hj : j < n) (S : Finset V)
    (hs : S.card ≤ 2*2^l) : Nonempty (OnSubset p.dist S ((width:ℝ)^j*l)) := by sorry
end Network   namespace Geometry   variable {l n : ℕ} (G : Geometry l)
theorem bundleBound (hl : q ≤ G.O.L) (hn : n ≤ height l) (σ : Copies → Equiv.Perm G.F) (ex : Matching.expands σ) (ν : G.F ⊕ G.F → Law G.T)
    (budget : (Law.uniform (Copies × G.F)).avg (fun e => Plan.W G.O.d (ν (Matching.endL e)) (ν (Matching.endR σ e))) ≤ a * (q^n * G.O.L) / ((100 : ℕ) : ℝ))
    (large : 4011 * (q^n * G.O.L) < G.O.d.F ((Law.uniform (G.F ⊕ G.F)).bind ν)) : (univ.filter (fun x => G.O.d.F (ν x) ≤ 4 * a * (q^n * G.O.L))).card < Fintype.card G.F := by sorry
variable {Y Z : Type} {A : Stage G.X Y}
theorem edgeBounds (b : ℝ) (hb : 0 < b) (cap : b ≤ fee) (hl : q ≤ G.O.L) (f : G.X → G.T) (hn : n ≤ height l) (ch : Stage.Chain G.F G.O.adj G.O.dist n A) (x y : Y) (h : A.adj x y) :
    (∀ g : G.T → ℝ, variation ((A.label f x).mid (A.label f y)) g ≤ 4 * (q^n * G.O.L) * ((A.pair x y).avg (fun e => |g (f e.1) - g (f e.2)|) / G.O.L)) ∧
    ((A.pair x y).avg (fun e => G.O.d.D (f e.1) (f e.2)) / G.O.L ≤ b → G.O.d.F ((A.label f x).mid (A.label f y)) < a * (q^n * G.O.L) ∨
      4*a*(q^n * G.O.L) < G.O.d.F ((A.label f x).mid (A.label f y))) := by sorry
theorem ordinaryStop (b : ℝ) (hb : 0 < b) (cap : b ≤ fee) (hl : q ≤ G.O.L) (f : G.X → G.T) (hn : n ≤ height l) (ch : Stage.Chain G.F G.O.adj G.O.dist n A) (D : A.Division Z G.F)
    (x y : Z) (h : D.adj x y) (cheap : (D.up.edge f (n+1) x y).cost G.O.d.D ≤ b * (q * (q^n * G.O.L)))
    (wide : a * (q * (q^n * G.O.L)) ≤ G.O.d.F (D.up.edge f (n+1) x y).law) : (Law.uniform (Fin steps)).avg (fun j => (D.row f n x y j).rate (loss G.O.d (q^n*G.O.L))) ≤
      ((100 : ℕ) : ℝ) * (Law.uniform (Fin steps)).avg (fun j => (D.row f n x y j).rate (expense G.O.d b (q^n*G.O.L))) := by sorry
theorem rootStop (b : ℝ) (hb : 0 < b) (cap : b ≤ fee) (hl : q ≤ G.O.L) (f : G.X → G.T) (cheap : (G.root f).load G.O.d.D ≤ b * (q^height l * G.O.L))
    (wide : a * (q * (q^height l * G.O.L)) ≤ G.O.d.F ((Law.uniform (G.F ⊕ G.F)).bind (G.A.label f))) :
    (G.root f).rate (loss G.O.d (q^height l * G.O.L)) ≤ ((100 : ℕ) : ℝ) * (G.root f).rate (expense G.O.d b (q^height l * G.O.L)) := by sorry
end Geometry   end Gap
