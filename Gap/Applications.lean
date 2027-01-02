module
public import Gap.AllScales

@[expose] public section
noncomputable section
namespace Gap
open Finset
open scoped Classical

/-- The fixed-width construction at the scale used by the lower bound. -/
def exampleAt (l : ℕ) (hl : 1 + 100*q ≤ (l:ℝ)) : Geometry l :=
  (geometryExists l (by
    have h : (1310720000000:ℝ) ≤ l := le_trans (by norm_num [q]) hl
    exact_mod_cast h)).some

namespace Geometry
variable {l n : ℕ} (G : Geometry l)

theorem bundleBound (hl : q ≤ G.O.L) (hn : n ≤ height l) (σ : Copies → Equiv.Perm G.F)
    (ex : Matching.expands σ) (ν : G.F ⊕ G.F → Law G.T)
    (budget : (Law.uniform (Copies × G.F)).avg
      (fun e => Plan.W G.O.d (ν (Matching.endL e)) (ν (Matching.endR σ e))) ≤
        a * (q^n * G.O.L) / ((100 : ℕ) : ℝ))
    (large : 4011 * (q^n * G.O.L) < G.O.d.F ((Law.uniform (G.F ⊕ G.F)).bind ν)) :
    (univ.filter (fun x => G.O.d.F (ν x) ≤ 4 * a * (q^n * G.O.L))).card < Fintype.card G.F := by
  obtain ⟨D⟩ := (G.construction.geometry hl).2 n hn
  let := D.fo
  have budget' := budget
  rw [show ((100 : ℕ) : ℝ) = 100 by norm_num] at budget'
  exact Matching.countSmall σ (Fintype.card_fin _) ex _ ν (mul_pos (pow_pos qPos _) G.O.length)
    D.sets budget' large

variable {Y Z : Type} {A : Stage G.X Y}

theorem edgeBounds (b : ℝ) (hb : 0 < b) (cap : b ≤ fee) (hl : q ≤ G.O.L) (f : G.X → G.T) (hn : n ≤ height l)
    (ch : Stage.Chain G.F G.O.adj G.O.dist n A) (x y : Y) (h : A.adj x y) :
    (∀ g : G.T → ℝ, variation ((A.label f x).mid (A.label f y)) g ≤
      4 * (q^n * G.O.L) * ((A.pair x y).avg (fun e => |g (f e.1) - g (f e.2)|) / G.O.L)) ∧
    ((A.pair x y).avg (fun e => G.O.d.D (f e.1) (f e.2)) / G.O.L ≤ b →
      G.O.d.F ((A.label f x).mid (A.label f y)) < a * (q^n * G.O.L) ∨
      4*a*(q^n * G.O.L) < G.O.d.F ((A.label f x).mid (A.label f y))) := by
  have hp := G.O.length
  constructor
  · intro g
    apply (Stage.scalar f ch x y h g).trans
    exact le_of_eq (by field_simp)
  · intro cheap
    obtain ⟨D⟩ := (G.construction.geometry hl).2 n hn
    let := D.fo
    have tr := Stage.tree f ch x y h
    apply tr.spread G.O.d (mul_pos (pow_pos qPos _) hp) D.balls b hb cap
    rw [div_le_iff₀ hp] at cheap
    simp only [Stage.edge]
    linarith only [mul_le_mul_of_nonneg_left cheap (pow_pos qPos n).le]

theorem ordinaryStop (b : ℝ) (hb : 0 < b) (cap : b ≤ fee) (hl : q ≤ G.O.L) (f : G.X → G.T) (hn : n ≤ height l)
    (ch : Stage.Chain G.F G.O.adj G.O.dist n A) (D : A.Division Z G.F)
    (x y : Z) (h : D.adj x y)
    (cheap : (D.up.edge f (n+1) x y).cost G.O.d.D ≤ b * (q * (q^n * G.O.L)))
    (wide : a * (q * (q^n * G.O.L)) ≤ G.O.d.F (D.up.edge f (n+1) x y).law) :
    (Law.uniform (Fin steps)).avg (fun j => (D.row f n x y j).rate (loss G.O.d (q^n*G.O.L))) ≤
      ((100 : ℕ) : ℝ) * (Law.uniform (Fin steps)).avg
        (fun j => (D.row f n x y j).rate (expense G.O.d b (q^n*G.O.L))) := by
  rw [show ((100 : ℕ) : ℝ) = 100 by norm_num]
  obtain ⟨P⟩ := (G.construction.geometry hl).2 n hn
  let := P.fo
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < Fintype.card (Fin steps))
  rw [uniformSum,mul_left_comm,uniformSum,Fin.sum_univ_eq_sum_range (f := fun j =>
    (D.row f n x y j).rate (loss G.O.d (q^n*G.O.L))),Fin.sum_univ_eq_sum_range (f := fun j =>
    (D.row f n x y j).rate (expense G.O.d b (q^n*G.O.L)))]
  refine (D.step f n x y h).stop (n := n) G.O.d b hb cap (mul_pos (pow_pos qPos _) G.O.length) P.sets P.balls
    (D.joined f n x y h) ?_ cheap wide
  intro j hj i
  exact Stage.tree f ch _ _ (D.child x y h j hj i.1 i.2)

def root (f : G.X → G.T) : Segment G.T (Copies × G.F) :=
  ⟨Law.uniform _,fun e => G.A.edge f (height l) (Matching.endL e) (Matching.endR G.σ e)⟩

theorem rootStop (b : ℝ) (hb : 0 < b) (cap : b ≤ fee) (hl : q ≤ G.O.L) (f : G.X → G.T)
    (cheap : (G.root f).load G.O.d.D ≤ b * (q^height l * G.O.L))
    (wide : a * (q * (q^height l * G.O.L)) ≤
      G.O.d.F ((Law.uniform (G.F ⊕ G.F)).bind (G.A.label f))) :
    (G.root f).rate (loss G.O.d (q^height l * G.O.L)) ≤
      ((100 : ℕ) : ℝ) * (G.root f).rate (expense G.O.d b (q^height l * G.O.L)) := by
  rw [show ((100 : ℕ) : ℝ) = 100 by norm_num]
  obtain ⟨P⟩ := (G.construction.geometry hl).2 _ le_rfl
  let := P.fo
  exact (G.root f).rootStop G.O.d b hb cap (mul_pos (pow_pos qPos _) G.O.length) P.sets P.balls
    (Matching.bundle G.σ (Fintype.card_fin _) G.expansion) (G.A.label f)
    ⟨rfl,fun _ => rfl,fun _ => rfl⟩
    (fun i => Stage.tree f G.construction.chain _ _ (G.top i)) cheap wide
end Geometry
end Gap
