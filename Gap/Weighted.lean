module
public import Gap.EarthRound
public import Gap.General
public import Gap.Graphs

@[expose] public section
noncomputable section
namespace Gap
open Finset Sum
open scoped Classical

/-- All finite cost graphs. The two summands distinguish nonterminals from
terminals. The edge index permits loops, parallel edges and terminal pairs. -/
structure Problem where
  X : Type
  T : Type
  J : Type
  [fx : Fintype X]
  [ft : Fintype T]
  [fj : Fintype J]
  [nt : Nonempty T]
  d : Distance T
  strict : ∀ x y, x ≠ y → 0 < d.D x y
  left : J → X ⊕ T
  right : J → X ⊕ T
  w : J → ℝ
  pos : ∀ j, 0 ≤ w j

attribute [instance] Problem.fx Problem.ft Problem.fj Problem.nt

namespace Problem
variable (A : Problem)

def cost (b : A.X ⊕ A.T → A.X ⊕ A.T → ℝ) := ∑ j, A.w j * b (A.left j) (A.right j)

def integral (f : A.X → A.T) :=
  let l := Sum.elim f id
  A.cost fun x y => A.d.D (l x) (l y)

def earth (μ : A.X → Law A.T) :=
  let l := Sum.elim μ Law.atom
  A.cost fun x y => Plan.W A.d (l x) (l y)

def feasible := {m : Distance (A.X ⊕ A.T) // ∀ x y, m.D (inr x) (inr y) = A.d.D x y}

def metric (m : A.feasible) := A.cost m.val.D

def I := sInf (Set.range A.integral)
def E := sInf (Set.range A.earth)
def P := sInf (Set.range A.metric)

theorem lower (f : A.X → A.T) : A.I ≤ A.integral f := by
  refine csInf_le (s := Set.range A.integral) ⟨0,?_⟩ ⟨f,rfl⟩
  rintro _ ⟨g,rfl⟩
  exact sum_nonneg fun j _ => mul_nonneg (A.pos j) (A.d.pos _ _)

theorem rounded {b : A.X ⊕ A.T → A.X ⊕ A.T → ℝ} {c : ℝ}
    (r : Rounds A.d inr b c) : A.I ≤ c * A.cost b := by
  obtain ⟨Γ,_,p,f,fix,pair⟩ := r
  have h (γ) : A.I ≤ A.cost (fun x y => A.d.D (f γ x) (f γ y)) := by
    have e : Sum.elim (fun x => f γ (inl x)) id = f γ := by
      funext x; cases x <;> simp [fix]
    simpa only [integral,e] using A.lower (fun x => f γ (inl x))
  apply (p.lower h).trans
  unfold cost
  rw [Law.sums,mul_sum]
  apply sum_le_sum
  intro j _
  rw [Law.mul,mul_left_comm c]
  exact mul_le_mul_of_nonneg_left (pair _ _) (A.pos _)

theorem earthOrder : A.P ≤ A.E := by
  inhabit A.T
  refine le_csInf (s := Set.range A.earth) ⟨_,fun _ => Law.atom default,rfl⟩ ?_
  rintro _ ⟨μ,rfl⟩
  let f := Sum.elim μ Law.atom
  let d := Plan.dual A.d
  let m : A.feasible := ⟨⟨fun x y => d.D (f x) (f y),fun _ => d.refl _,fun _ _ => d.symm _ _,
    fun _ _ _ => d.tri _ _ _⟩,fun x y => Plan.onAtoms A.d x y⟩
  have a : A.P ≤ A.metric m := csInf_le (s := Set.range A.metric)
    ⟨0,by rintro _ ⟨v,rfl⟩; exact sum_nonneg fun j _ => mul_nonneg (A.pos _) (v.val.pos _ _)⟩
    ⟨m,rfl⟩
  exact a.trans (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
    (Plan.dual_le _ _ _) (A.pos j))

theorem metricBound (c : ℝ) (hc : 0 < c)
    (r : ∀ m : A.feasible, Rounds A.d inr m.val.D c) : A.I ≤ c*A.P := by
  inhabit A.T
  let f := Sum.elim (fun _ : A.X => (default : A.T)) id
  let m : A.feasible := ⟨⟨fun x y => A.d.D (f x) (f y),fun _ => A.d.refl _,
    fun _ _ => A.d.symm _ _,fun _ _ _ => A.d.tri _ _ _⟩,fun _ _ => rfl⟩
  apply (div_le_iff₀' hc).mp
  refine le_csInf (s := Set.range A.metric) ⟨_,m,rfl⟩ ?_
  rintro _ ⟨v,rfl⟩
  exact (div_le_iff₀' hc).mpr (A.rounded (r v))

theorem comparisons {R : ℝ} (hR : 1 ≤ R) (asp : Aspect A.d R) :
    A.I ≤ 432*Round.F (Fintype.card A.T)*A.P ∧ A.I ≤ 10*R*A.P ∧ A.I ≤ 70*√R*A.E := by
  obtain ⟨r,hr,low,high⟩ := asp
  refine ⟨A.metricBound _ (mul_pos (by norm_num) (Round.F_pos (by positivity))) fun m =>
    Round.general m.val A.d inr m.property A.strict,
    A.metricBound _ (by positivity) fun m =>
      Round.metricRound m.val m.property hr low high hR,?_⟩
  inhabit A.T
  have hc : 0 < 70*√R := by positivity
  apply (div_le_iff₀' hc).mp
  refine le_csInf (s := Set.range A.earth) ⟨_,fun _ => Law.atom default,rfl⟩ ?_
  rintro _ ⟨μ,rfl⟩
  exact (div_le_iff₀' hc).mpr (A.rounded (Proposal.earthRound inr
    (Sum.elim μ Law.atom) (fun _ => rfl) hr low high hR))
end Problem

namespace Instance
variable {X T : Type} [Fintype X] [Fintype T] [Nonempty T] (G : Instance X T)

def problem : Problem where
  X := X
  T := T
  J := (X × X) ⊕ (X × T)
  d := G.d
  strict := G.strict
  left := Sum.elim (fun x => inl x.1) (fun x => inl x.1)
  right := Sum.elim (fun x => inl x.2) (fun x => inr x.2)
  w := Sum.elim G.edges.w (fun e => G.pins.w e / G.L)
  pos j := by
    cases j with
    | inl e => exact G.edges.pos e
    | inr e => exact div_nonneg (G.pins.pos e) G.length.le

theorem costEq (b : X ⊕ T → X ⊕ T → ℝ) :
    G.problem.cost b = G.edges.avg (fun z => b (inl z.1) (inl z.2)) +
      G.pins.avg (fun z => b (inl z.1) (inr z.2))/G.L := by
  change (∑ j : (X × X) ⊕ (X × T), G.problem.w j * b (G.problem.left j) (G.problem.right j)) = _
  rw [Fintype.sum_sum_type]
  simp [problem,Law.avg,div_mul_eq_mul_div,sum_div]

theorem optima : G.problem.I = G.I ∧ G.problem.E = G.E ∧ G.problem.P = G.P := by
  have i : G.problem.integral = G.integral := by
    funext f
    exact G.costEq (fun x y => G.d.D (Sum.elim f id x) (Sum.elim f id y))
  have e : G.problem.earth = G.earth := by
    funext μ
    exact G.costEq (fun x y => Plan.W G.d (Sum.elim μ Law.atom x) (Sum.elim μ Law.atom y))
  have m : G.problem.metric = G.metric := by
    funext v
    exact G.costEq v.val.D
  exact ⟨congrArg (fun f => sInf (Set.range f)) i,congrArg (fun f => sInf (Set.range f)) e,
    congrArg (fun f => sInf (Set.range f)) m⟩
end Instance
end Gap
