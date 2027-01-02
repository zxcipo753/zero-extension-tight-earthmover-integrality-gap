module
public import Gap.Tree

@[expose] public section
noncomputable section
namespace Gap
open Finset
open scoped Classical


variable {T V E : Type} [Fintype T] [Fintype V] [Fintype E]

def line (h : T → ℝ) : Distance T where
  D x y := |h x - h y|
  refl x := by simp
  symm x y := abs_sub_comm _ _
  tri x y z := abs_sub_le _ _ _

theorem deviation (p : Law T) (h : T → ℝ) :
    p.avg (fun x => |h x - p.avg h|) ≤ variation p h := by
  apply p.mono
  intro x
  simpa only [Law.sub, Law.const] using p.absAvg fun y => h x - h y

theorem variationMove (p r : Law T) (h : T → ℝ) {b : ℝ} (ht : (line h).test p r b) :
    variation p h ≤ 2*b + variation r h := by
  have step (x : T) : p.avg (fun y => |h x - h y|) ≤ b + r.avg (fun y => |h x - h y|) := by
    have hh := (le_abs_self _).trans (ht _ ((line h).radial x))
    simp only [line] at hh
    simp_rw [abs_sub_comm (h x)]
    linarith
  have h1 := p.mono step
  rw [Law.add,Law.const,Law.commute p r] at h1
  have step' (x : T) : p.avg (fun y => |h y - h x|) ≤ b + r.avg (fun y => |h y - h x|) :=
    sub_le_iff_le_add.mp ((le_abs_self _).trans (ht _ ((line h).radial x)))
  have h2 := r.mono step'
  rw [Law.add,Law.const,Law.commute r r] at h2
  unfold variation
  linarith

theorem variationMix (p : Law V) (ν : V → Law T) (h : T → ℝ) :
    variation (p.bind ν) h ≤ variation p (fun x => (ν x).avg h) +
      2 * p.avg (fun x => variation (ν x) h) := by
  let m := fun x => (ν x).avg h
  let t := fun x => variation (ν x) h
  have pair (x y : V) :
      (ν x).avg (fun i => (ν y).avg fun j => |h i - h j|) ≤
        |m x - m y| + (t x + t y) := by
    have h1 := (ν x).mono fun i => (ν y).mono (f := fun j => |h i - h j|)
      (g := fun j => |h i - m x| + |m x - m y| + |h j - m y|) fun j => by
        linarith [abs_sub_le (h i) (m x) (h j),abs_sub_le (m x) (m y) (h j),
          abs_sub_comm (h j) (m y)]
    simp only [Law.add,Law.const] at h1
    unfold t m at *
    linarith [deviation (ν x) h,deviation (ν y) h]
  have h2 := p.mono fun x => p.mono (pair x)
  simp only [Law.add,Law.const] at h2
  unfold variation
  simp only [Law.bind_avg]
  have sw (x) : (ν x).avg (fun i => p.avg fun y => (ν y).avg fun j => |h i - h j|) =
      p.avg (fun y => (ν x).avg fun i => (ν y).avg fun j => |h i - h j|) := Law.commute _ _ _
  simp only [sw]
  unfold t m variation at h2
  linarith

theorem sameEnd (p r : Law T) (h : T → ℝ) :
    variation p h + variation r h ≤ 4 * variation (p.mid r) h := by
  have pos (x y : Law T) : 0 ≤ x.avg (fun i => y.avg fun j => |h i - h j|) :=
    x.lower fun i => y.lower fun j => abs_nonneg _
  simp only [variation,Law.mid_avg,Law.div,Law.add]
  linarith [pos p r,pos r p]

theorem Segment.scalar (R : Segment T E) (B : Bundle V E) (ν : V → Law T)
    (hi : R.Internal B ν) (h : T → ℝ)
    (ht : ∀ i, let c := R.child i; (line h).test c.left c.right (c.cost (line h).D))
    (ih : ∀ i, variation (R.child i).law h ≤ 4 * (R.child i).cost (line h).D) :
    variation (B.v.bind ν) h ≤ 116 * R.load (line h).D := by
  let m := fun x => (ν x).avg h
  let t := fun x => variation (ν x) h
  have hm : B.boundary m ≤ R.load (line h).D := by
    rw [Segment.load,hi.prob]
    apply B.e.mono
    intro i
    unfold m
    rw [← hi.left,← hi.right]
    exact ht i h (fun _ _ => le_rfl)
  have hh := B.e.mono (f := fun i => t (B.l i) + t (B.r i))
    (g := fun i => 16 * (R.child i).cost (line h).D) fun i => by
      unfold t
      rw [← hi.left,← hi.right]
      have hx := ih i
      unfold Edge.law at hx
      linarith [sameEnd (R.child i).left (R.child i).right h]
  rw [B.regular,Law.mul,← hi.prob] at hh
  change 2 * B.v.avg t ≤ 16 * R.load (line h).D at hh
  have hv : variation (B.v.bind ν) h ≤ variation B.v m + 2 * B.v.avg t := variationMix _ _ _
  linarith [B.poincare m]

theorem Tree.scalar {n : ℕ} {u : Edge T} (tr : Tree T n u) (h : T → ℝ) :
    variation u.law h ≤ 4 * u.cost (line h).D := by
  induction tr with
  | base x y =>
    simp [Edge.law,leaf,variation,line,abs_sub_comm (h y) (h x)]
    linarith [abs_nonneg (h x - h y)]
  | step S sub ih =>
    have ht := fun j hj i => (sub j hj i).transport (line h)
    obtain ⟨j,hj,hj',small⟩ := S.cheapest (line h).D fun j hj =>
      (S.row j).p.lower fun i => (sub j hj i).positive (line h).pos
    have near := variationMove _ _ h (S.nearby (line h) ht j hj hj')
    have one := (S.row j).scalar _ _ (S.inside j hj hj') h (ht j (by omega)) (ih j (by omega))
    linarith
end Gap
