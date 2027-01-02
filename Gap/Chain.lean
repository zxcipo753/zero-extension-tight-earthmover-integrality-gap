module
public import Gap.Matching
public import Gap.Descent
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section
noncomputable section
namespace Gap
open Finset Sum
open scoped Classical

abbrev Copies := Fin 100
def steps : ℕ := 100 * 4013 * 40960000000
instance : NeZero steps := ⟨by norm_num [steps]⟩
theorem stepsQ : (steps : ℝ) = q := by norm_num [q,steps]
theorem qPos : 0 < q := by norm_num [q]

variable {X T Y Z F Ω : Type} [Fintype X] [Fintype T] [Fintype F] [Nonempty F]

theorem Law.byAvg (p r : Law T) (h : ∀ g, p.avg g = r.avg g) : p = r := by
  have hw : p.w = r.w := by
    funext t
    simpa [Law.avg] using h (fun x => if x = t then 1 else 0)
  cases p
  cases r
  congr

/-- Two distinct descendant experiments at the same level. -/
structure Stage (X Y : Type) [Fintype X] where
  adj : Y → Y → Prop
  dist : Y → Y → ℝ
  vertex : Y → Law X
  pair : Y → Y → Law (X × X)

namespace Stage
variable (A : Stage X Y) (f : X → T) (n : ℕ)

def start (R : X → X → Prop) (d : X → X → ℝ) : Stage X X :=
  ⟨R,d,Law.atom,fun x y => Law.atom (x,y)⟩

def label (y : Y) := (A.vertex y).bind (fun x => Law.atom (f x))

def edge (x y : Y) : Edge T :=
  ⟨A.label f x,A.label f y,fun k => q^n * (A.pair x y).avg (fun e => k (f e.1) (f e.2))⟩

/-- End matchings are indexed with repetitions. The intermediate rows
have a separate matching for each of the hundred indices. -/
structure Division (Z F : Type) [Fintype F] where
  adj : Z → Z → Prop
  dist : Z → Z → ℝ
  corner : Z → F → Y
  layer : Z → Z → ℕ → F → Y
  perm : Z → Z → ℕ → Copies → Equiv.Perm F
  init : ∀ x y, adj x y → layer x y 0 = corner x
  final : ∀ x y, adj x y → layer x y steps = corner y
  child : ∀ x y, adj x y → ∀ j < steps, ∀ i u,
    A.adj (layer x y j u) (layer x y (j+1) (perm x y j i u))
  expansion : ∀ x y, adj x y → ∀ j, 0 < j → j+1 < steps → Matching.expands (perm x y j)
  projection : ∀ x y i j, q * dist x y ≤ A.dist (corner x i) (corner y j)

namespace Division
variable {A} (D : A.Division Z F) (x y : Z)

def left (j : ℕ) (e : Copies × F) := D.layer x y j e.2
def right (j : ℕ) (e : Copies × F) := D.layer x y (j+1) (D.perm x y j e.1 e.2)

def up : Stage X Z where
  adj := D.adj
  dist := D.dist
  vertex z := (Law.uniform F).bind (fun i => A.vertex (D.corner z i))
  pair z w := (Law.uniform (Fin steps)).bind fun j =>
    (Law.uniform (Copies × F)).bind fun e => A.pair (D.left z w j e) (D.right z w j e)

def row (j : ℕ) : Segment T (Copies × F) :=
  ⟨Law.uniform _, fun e => A.edge f n (D.left x y j e) (D.right x y j e)⟩

def mean (j : ℕ) : Law T := (Law.uniform F).bind fun u => A.label f (D.layer x y j u)

theorem firstRate (j : ℕ) (g : Law T → ℝ) :
    (D.row f n x y j).rate (fun c => g c.left) =
      (Law.uniform F).avg (fun u => g (A.label f (D.layer x y j u))) :=
  Matching.rowAvg (I := Copies) (fun u => g (A.label f (D.layer x y j u)))

theorem lastRate (j : ℕ) (g : Law T → ℝ) :
    (D.row f n x y j).rate (fun c => g c.right) =
      (Law.uniform F).avg (fun u => g (A.label f (D.layer x y (j+1) u))) :=
  Matching.colAvg (D.perm x y j) (fun u => g (A.label f (D.layer x y (j+1) u)))

theorem split (k : T → T → ℝ) :
    (D.up.edge f (n+1) x y).cost k = ∑ j ∈ range steps, (D.row f n x y j).load k := by
  let g := fun j : ℕ => (Law.uniform (Copies × F)).avg fun e =>
    (A.pair (D.left x y j e) (D.right x y j e)).avg fun p => k (f p.1) (f p.2)
  have hs : q * (Law.uniform (Fin steps)).avg (fun i => g i) = ∑ j ∈ range steps, g j := by
    rw [← Fin.sum_univ_eq_sum_range,← uniformSum,Fintype.card_fin,stepsQ]
  simp only [edge,up,Law.bind_avg,row,Segment.load,Law.mul,← mul_sum]
  rw [pow_succ,mul_assoc]
  exact congrArg (q^n * ·) hs

def internalBundle (h : D.adj x y) (j : ℕ) : Bundle (F ⊕ F) (Copies × F) :=
  if hj : 0 < j ∧ j+1 < steps then
    Matching.bundle (D.perm x y j) (Fintype.card_fin _) (D.expansion x y h j hj.1 hj.2)
  else
    Matching.bundle (D.perm x y 1) (Fintype.card_fin _)
      (D.expansion x y h 1 (by decide) (by norm_num [steps]))

def step (h : D.adj x y) : Step T (F ⊕ F) (Copies × F) (D.up.edge f (n+1) x y) where
  m := steps
  size := stepsQ
  row := D.row f n x y
  layer := D.mean f x y
  start := by
    apply Law.byAvg
    intro g
    simp only [mean,D.init x y h,edge,up,label,Law.bind_avg,Law.atom_avg]
  finish := by
    apply Law.byAvg
    intro g
    simp only [mean,D.final x y h,edge,up,label,Law.bind_avg,Law.atom_avg]
  first j _ := by
    apply Law.byAvg
    intro g
    rw [Segment.first,Law.bind_avg,mean,Law.bind_avg]
    exact D.firstRate f n x y j (fun p => p.avg g)
  last j _ := by
    apply Law.byAvg
    intro g
    rw [Segment.last,Law.bind_avg,mean,Law.bind_avg]
    exact D.lastRate f n x y j (fun p => p.avg g)
  B := D.internalBundle x y h
  ν j := Sum.elim (fun u => A.label f (D.layer x y j u))
    (fun u => A.label f (D.layer x y (j+1) u))
  inside j hj hj' := by
    rw [internalBundle,dite_eq_left ⟨hj,hj'⟩]
    exact ⟨rfl,fun _ => rfl,fun _ => rfl⟩
  split := D.split f n x y

theorem joined (h : D.adj x y) : (D.step f n x y h).joined := by
  intro j _ g
  exact (D.lastRate f n x y j g).trans (D.firstRate f n x y (j+1) g).symm
end Division

inductive Chain (F : Type) [Fintype F] [Nonempty F] (R : X → X → Prop)
    (d : X → X → ℝ) : {Y : Type} → ℕ → Stage X Y → Prop
  | base : Chain F R d 0 (start R d)
  | more {Y Z : Type} {n : ℕ} {A : Stage X Y} (prev : Chain F R d n A)
      (D : A.Division Z F) : Chain F R d (n+1) D.up

variable {A n} {R : X → X → Prop} {d : X → X → ℝ}

theorem startEdge (x y : X) : (start R d).edge f 0 x y = leaf (f x) (f y) := by
  have h (v : X) : (start R d).label f v = Law.atom (f v) := by
    apply Law.byAvg
    intro g
    simp [start,label]
  simp [edge,leaf,start,show ∀ v, (Stage.mk R d Law.atom (fun x y => Law.atom (x,y))).label f v =
    Law.atom (f v) from h]

theorem tree (ch : Chain F R d n A) (x y : Y) (h : A.adj x y) : Tree T n (A.edge f n x y) := by
  induction ch with
  | base => rw [startEdge]; exact Tree.base _ _
  | more prev D ih =>
    apply Tree.step (D.step f _ x y h)
    intro j hj i
    exact ih _ _ (D.child x y h j hj i.1 i.2)

theorem scalar (ch : Chain F R d n A) (x y : Y) (h : A.adj x y) (g : T → ℝ) :
    variation ((A.label f x).mid (A.label f y)) g ≤
    4 * (q^n * (A.pair x y).avg (fun e => |g (f e.1) - g (f e.2)|)) :=
  (tree f ch x y h).scalar g

structure LocalData (dT : Distance T) (F : Type) (s : ℝ) where
  Ω : Type
  [fo : Fintype Ω]
  sets : SmallSets dT (F ⊕ F) Ω s
  balls : Balls dT Ω (a*s)

theorem built (ch : Chain F R d n A) (dT : Distance T) {L : ℝ} (hl : 0 < L)
    (geom : ∀ j < n, Nonempty (LocalData dT F (q^j * L)))
    (x y : Y) (h : A.adj x y) : Built dT n (q^n * L) (A.edge f n x y) := by
  induction ch with
  | base =>
    rw [startEdge,pow_zero,one_mul]
    exact Built.base _ _ hl
  | @more Y Z k A prev D ih =>
    obtain ⟨P⟩ := geom k (by omega)
    let := P.fo
    rw [pow_succ',mul_assoc]
    apply Built.step (D.step f k x y h) (mul_pos (pow_pos qPos _) hl)
      P.sets P.balls (D.joined f k x y h)
    intro j hj i
    exact ih (fun r hr => geom r (by omega)) _ _ (D.child x y h j hj i.1 i.2)
end Stage
end Gap
