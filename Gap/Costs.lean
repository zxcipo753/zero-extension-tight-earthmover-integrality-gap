module
public import Gap.Raise
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section
noncomputable section
namespace Gap
open Finset Sum Real
open scoped Classical

variable {T U X F : Type} [Fintype T] [Fintype U] [Fintype X] [Fintype F] [Nonempty F]
  {h Q z : ℝ} {l : ℕ}

theorem Law.onSupport (p : Law T) (f : T → ℝ) (c : ℝ) (b : ∀ x, 0 < p.w x → f x ≤ c) :
    p.avg f ≤ c := by
  apply le_trans _ (p.const c).le
  apply sum_le_sum
  intro x _
  rcases (p.pos x).eq_or_lt with e|e
  · simp [← e]
  · exact mul_le_mul_of_nonneg_left (b x e) e.le

theorem Instance.smoothCost (G : Instance X T) (C : G.Corners F)
    (hh : 0 ≤ h) (hq : 1 ≤ Q) (s : Smooth G.d G.L Q h) :
    (G.raised hh).E ≤ (1+h/Q)*q + (2000*Q*G.L+h)/G.L := by
  obtain ⟨K,act,near⟩ := s
  let p := Law.uniform F
  let μ := fun x => p.bind fun i => K (C.point x i)
  apply ((G.raised hh).upper μ).trans
  refine add_le_add (G.edges.onSupport _ _ ?_)
    (div_le_div_of_nonneg_right (G.pins.onSupport _ _ ?_) G.length.le)
  · intro e he
    obtain ⟨σ,hσ⟩ := C.walk e he
    have m := shipMix p (fun i => K (C.point e.1 i)) (fun i => K (C.point e.2 (σ i)))
      _ (fun i => act (C.point e.1 i) (C.point e.2 (σ i)))
    have eq : p.bind (fun i => K (C.point e.2 (σ i))) = μ e.2 := by
      apply Law.byAvg
      intro f
      simp only [μ,Law.bind_avg]
      exact Equiv.sum_comp σ (fun i => (1:ℝ)/Fintype.card F * (K (C.point e.2 i)).avg f)
    rw [eq,Law.mul] at m
    obtain ⟨π,hπ⟩ := m
    apply (Plan.bound _ π).trans
    simp only [Plan.price,raisedD]
    exact hπ.trans (mul_le_mul_of_nonneg_left (p.upper hσ) (by positivity))
  · intro e he
    apply (Plan.bound _ (Plan.independent (μ e.1) (Law.atom e.2))).trans
    simp only [Plan.price,Plan.independent,μ,Law.bind_avg,Law.atom_avg,raisedD,surcharge]
    apply p.upper
    intro i
    let t := C.point e.1 i
    have m := (K t).mono (f := fun y => G.d.D y e.2 + if y = e.2 then 0 else h)
      (g := fun y => G.d.D t y + (1000*G.L+h)) (fun y => by
        have a := G.d.tri y t e.2
        rw [G.d.symm y t] at a
        have b : G.d.D t e.2 ≤ 1000*G.L := C.diameter e he i
        split <;> linarith)
    conv_rhs at m => rw [Law.add,Law.const]
    exact m.trans (by linarith [near t,G.length])

theorem powerChoice (hz : 1 ≤ z) (bound : z ≤ (l:ℝ)) :
    ∃ j ≤ height l, z ≤ q^j ∧ q^j ≤ q*z := by
  have ex : ∃ j : ℕ, z ≤ q^j := ⟨_,bound.trans (heightLower l)⟩
  refine ⟨Nat.find ex,Nat.find_min' ex (bound.trans (heightLower l)),Nat.find_spec ex,?_⟩
  cases he : Nat.find ex with
  | zero => rw [pow_zero]; exact one_le_mul_of_one_le_of_one_le (by norm_num [q]) hz
  | succ j =>
    have a : q^j < z := lt_of_not_ge (Nat.find_min ex (by omega : j < Nat.find ex))
    rw [pow_succ']; exact mul_le_mul_of_nonneg_left a.le qPos.le

def priceCoeff := 2002*q+1

theorem Geometry.costs (G : Geometry l) (large : 1+100*q ≤ (l:ℝ)) (t : G.T)
    (U : Type) [Fintype U] (hz : 1 ≤ z) (cap : z^2 ≤ (l:ℝ)) :
    let H := (((G.asTower large).instanceOf.pad t U).raised (sq_nonneg z))
    0 < H.P ∧ H.P ≤ q+1001 ∧ H.E ≤ priceCoeff*z ∧ (l:ℝ)*fee/101 ≤ H.I := by
  let D := G.asTower large
  let B := D.instanceOf
  let H := B.pad t U
  have scale : B.L = l := D.scale
  have b := B.length
  have hl : q ≤ G.O.L := by rw [G.scale]; linarith [qPos]
  obtain ⟨C⟩ := D.O.corners D.p D.v D.feasibleEdges
  obtain ⟨x,u,v,ne,hu,hv⟩ := D.O.twoPins D.p D.v
  have pin (y : G.T) (hy : 0 < B.pins.w (x,y)) :
      0 < (H.raised (sq_nonneg z)).pins.w (x,inl y) :=
    (B.pins.bindSupport _ _).mpr ⟨(x,y),hy,(Law.atomSupport _ _).mpr rfl⟩
  obtain ⟨j,hj,lo,hi⟩ := powerChoice hz (show z ≤ (l:ℝ) by nlinarith)
  have smooth := G.construction.intermediate hl j (Nat.le_succ_of_le hj) _ (sq_nonneg z)
  have pe := B.padding t U
  have cheap : B.E ≤ q+1000 := B.cheap C
  have cap' : z^2 ≤ B.L := cap.trans_eq scale.symm
  refine ⟨(H.raised (sq_nonneg z)).positive x _ _ (fun h => ne (Sum.inl.inj h))
    (pin u hu) (pin v hv),?_,?_,?_⟩
  · apply (H.raisedP (sq_nonneg z)).trans
    have e : H.E ≤ B.E := pe.2.1
    have a : z^2/2/H.L ≤ 1 := (div_le_iff₀ b).mpr (by linarith)
    linarith [H.order.1]
  · apply (B.paddedEarth (sq_nonneg z) t U).trans
    apply (B.smoothCost C (sq_nonneg z) (hz.trans lo) smooth).trans
    have qz : z^2/q^j ≤ z := (div_le_iff₀ (pow_pos qPos j)).mpr (by nlinarith)
    have div : (2000*q^j*B.L+z^2)/B.L ≤ 2000*q^j+1 :=
      (div_le_iff₀ b).mpr (by linarith)
    unfold priceCoeff
    linarith [mul_le_mul_of_nonneg_right qz qPos.le,mul_le_mul_of_nonneg_left hz qPos.le]
  · have a := B.lower D.hierarchy
    rw [scale] at a
    exact a.trans (pe.1.trans (H.raisedI (sq_nonneg z)))
end Gap
