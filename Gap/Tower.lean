module
public import Gap.Origin

@[expose] public section
noncomputable section
namespace Gap
open Finset Real
open scoped Classical

/-- The inputs concern the geometry of a finite sequence of lifts.
Neither a labeling nor a cost distribution is part of this data. -/
structure Tower (C : ℝ) (l : ℕ) where
  X : Type
  T : Type
  F : Type
  [fx : Fintype X]
  [ft : Fintype T]
  [ff : Fintype F]
  [nt : Nonempty T]
  [nf : Nontrivial F]
  O : Origin X T F
  n : ℕ
  A : Stage X (F ⊕ F)
  chain : Stage.Chain F O.adj O.dist n A
  σ : Copies → Equiv.Perm F
  expansion : Matching.expands σ
  top : ∀ e, A.adj (Matching.endL e) (Matching.endR σ e)
  nonneg : ∀ x y, 0 ≤ A.dist x y
  cap : ∀ x, (univ.filter fun y => A.dist x y ≤ O.L/16).card ≤ Fintype.card F
  localData : ∀ j ≤ n, Nonempty (Stage.LocalData O.d F (q^j * O.L))
  scale : O.L = l
  height : O.L ≤ q^n
  size : Fintype.card X ≤ Fintype.card T
  envelope : log (Fintype.card T) ≤ C*l*log l

attribute [instance] Tower.fx Tower.ft Tower.ff Tower.nt Tower.nf

namespace Tower
variable {C : ℝ} {l : ℕ} (D : Tower C l)

def v := (Law.uniform (D.F ⊕ D.F)).bind D.A.vertex

def p := (Law.uniform (Copies × D.F)).bind (fun e =>
  D.A.pair (Matching.endL e) (Matching.endR D.σ e))

def instanceOf := D.O.make D.p D.v

def root (f : D.X → D.T) : Segment D.T (Copies × D.F) :=
  ⟨Law.uniform _,fun e => D.A.edge f D.n (Matching.endL e) (Matching.endR D.σ e)⟩

theorem feasibleEdges (e) (h : 0 < D.p.w e) : D.O.adj e.1 e.2 := by
  rw [p,Law.bindSupport] at h
  obtain ⟨i,_,hi⟩ := h
  exact Stage.support D.chain _ _ (D.top i) e hi

theorem spreadPins :
    q * (q^D.n * D.O.L) / 32 ≤
      D.instanceOf.pins.avg (fun e => D.instanceOf.pins.avg fun e' => D.O.d.D e.2 e'.2) := by
  apply le_trans _ (D.O.far D.v)
  rw [mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ qPos.le
  rw [mul_div_assoc]
  have h := topMean D.A.dist D.O.L D.O.length D.nonneg D.cap
  apply (mul_le_mul_of_nonneg_left h (pow_pos qPos D.n).le).trans
  simp only [v,Law.bind_avg,← Law.mul]
  apply Law.mono
  intro x
  rw [Law.commute (D.A.vertex x)]
  exact Law.mono _ (Stage.separation D.chain x)

theorem hierarchy (f : D.X → D.T) : Nonempty (D.instanceOf.Hierarchy f) := by
  obtain ⟨g⟩ := D.localData D.n le_rfl
  let := g.fo
  let B := Matching.bundle D.σ (Fintype.card_fin 100) D.expansion
  refine ⟨{ V := D.F ⊕ D.F
            IEdge := Copies × D.F
            Ω := g.Ω
            n := D.n
            s := q^D.n * D.O.L
            scale := mul_le_mul_of_nonneg_right D.height D.O.length.le
            R := D.root f
            B := B
            ν := D.A.label f
            internal := ⟨rfl,fun _ => rfl,fun _ => rfl⟩
            children := fun i => Stage.built f D.chain D.O.d D.O.length
              (fun j hj => D.localData j hj.le) _ _ (D.top i)
            sets := g.sets
            balls := g.balls
            vertices := ?_
            edges := ?_
            separated := D.spreadPins }⟩
  · apply Law.byAvg
    intro k
    simp only [B,Matching.bundle,instanceOf,Origin.make,v,Origin.attach,Stage.label,
      Law.bind_avg,Law.atom_avg,Law.const]
  · intro k
    simp only [instanceOf,Origin.make,p,root,Segment.load,Stage.edge,Law.bind_avg,Law.mul]
    ring

include D in
theorem model : Nonempty (Model C l) := by
  obtain ⟨c⟩ := D.O.corners D.p D.v D.feasibleEdges
  obtain ⟨x,t,u,ne,h,h'⟩ := D.O.twoPins D.p D.v
  exact ⟨⟨D.X,D.T,D.F,D.instanceOf,c,D.hierarchy,x,t,u,ne,h,h',D.scale,D.size,D.envelope⟩⟩
end Tower

theorem towerComparison (C : ℝ) (N : ℕ) (hc : 1 ≤ C) (hn : 2 ≤ N)
    (hn' : 1 ≤ log N) (family : ∀ l ≥ N, Nonempty (Tower C l)) :
    ∃ c : ℝ, 0 < c ∧ ∃ k₀ : ℕ, ∀ k ≥ k₀,
      (∃ A : Example, Fintype.card A.T = k ∧ A.ratios (c * rateTwo k)) ∧
      (∃ A : Example, A.excludes k ∧ A.ratios (c * rateTwo k)) :=
  graphComparison C N hc hn hn' (fun l hl => (family l hl).some.model)
end Gap
