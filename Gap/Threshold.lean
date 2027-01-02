module
public import Gap.Proposals
public import Gap.Bands
public import Gap.Transport
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section
noncomputable section
namespace Gap
open Finset Real
open scoped Classical

variable {V T Ω : Type} [Fintype V] [Fintype T] [Nonempty T] [Fintype Ω]

def Aspect (D : Distance T) (R : ℝ) :=
  ∃ r : ℝ, 0 < r ∧ (∀ x y, x ≠ y → r ≤ D.D x y) ∧ ∀ x y, D.D x y ≤ r*R

def Rounds (D : Distance T) (ι : T → V) (b : V → V → ℝ) (c : ℝ) :=
  ∃ (Γ : Type) (_ : Fintype Γ) (μ : Law Γ) (f : Γ → V → T),
    (∀ γ t, f γ (ι t) = t) ∧ ∀ x y, μ.avg (fun γ => D.D (f γ x) (f γ y)) ≤ c * b x y

namespace Round
variable {D : Distance T} {ι : T → V} {R r : ℝ}

omit [Fintype T] in
theorem threshold (H : V → ℝ) (b : V → V → ℝ) (lip : ∀ x y, |H x - H y| ≤ b x y)
    {a u M B C : ℝ} (ha : 0 < a) (hu : a < u)
    (hm : 0 ≤ M) (hB : 0 ≤ B) (hC : M + B/(u-a) ≤ C)
    (diam : ∀ x y, D.D x y ≤ B) (fix : ∀ t, H (ι t) = 0)
    (μ : Law Ω) (f : Ω → V → T) (keep : ∀ w t, f w (ι t) = t)
    (localBound : ∀ x y, H x < u → H y < u →
      μ.avg (fun w => D.D (f w x) (f w y)) ≤ M * b x y) : Rounds D ι b C := by
  inhabit T
  let pts := univ.image H
  let m := IntervalMesh.build a u hu pts
  let p := m.uniformLaw hu
  let g (i : Fin m.n) (w : Ω) (x : V) := if H x < m.midPt i then f w x else default
  have mem (x) : H x ∈ pts := mem_image_of_mem _ (mem_univ x)
  have lo (i) := (m.a_le_lo i).trans_lt (m.lo_lt_midPt i)
  have hi (i) := (m.midPt_lt_hi i).trans_le (m.hi_le_b i)
  have ne (x i) : H x ≠ m.midPt i := by
    rcases m.no_pt_inside (mem x) i with h|h <;>
      linarith [m.lo_lt_midPt i,m.midPt_lt_hi i]
  refine ⟨Fin m.n × Ω,inferInstance,p.prod μ,fun z => g z.1 z.2,?_,?_⟩
  · intro z t
    simp [g,fix,ha.trans (lo z.1),keep]
  intro x y
  have hb := (abs_nonneg _).trans (lip x y)
  let l := min (H x) (H y)
  let v := max (H x) (H y)
  let cut := fun i => l < m.midPt i ∧ m.midPt i < v
  have splitBound : p.prob cut ≤ b x y / (u-a) := by
    have ml : l ∈ pts := by unfold l; rcases min_choice (H x) (H y) with e|e <;> rw [e] <;> apply mem
    have mv : v ∈ pts := by unfold v; rcases max_choice (H x) (H y) with e|e <;> rw [e] <;> apply mem
    apply (m.uniformLaw_prob_between hu (min_le_max) ml mv).trans
    apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr hu.le)
    rw [show v - l = |H x - H y| by
      unfold l v; rcases le_total (H x) (H y) with h|h
      · rw [min_eq_left h,max_eq_right h,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h)]
      · rw [min_eq_right h,max_eq_left h,abs_of_nonneg (sub_nonneg.mpr h)]]
    exact lip x y
  rw [Law.prod_avg]
  have hp := mul_nonneg hm hb
  apply le_trans (b := p.avg (fun i => M*b x y + B*bit (cut i)))
  · apply p.mono
    intro i
    by_cases c : cut i
    · simp only [bit,ite_eq_left c,mul_one]
      exact (μ.upper fun _ => diam _ _).trans (le_add_of_nonneg_left hp)
    simp only [bit,ite_eq_right c,mul_zero,add_zero]
    by_cases hx : H x < m.midPt i
    · have hy : H y < m.midPt i := lt_of_not_ge fun h => c
        ⟨(min_le_left _ _).trans_lt hx,(lt_of_le_of_ne h (Ne.symm (ne y i))).trans_le (le_max_right _ _)⟩
      simp only [g,hx,hy,ite_true]
      exact localBound _ _ (hx.trans (hi i)) (hy.trans (hi i))
    · have hy : ¬ H y < m.midPt i := fun h => c
        ⟨(min_le_right _ _).trans_lt h,((not_lt.mp hx).lt_of_ne (Ne.symm (ne x i))).trans_le (le_max_left _ _)⟩
      simpa only [g,hx,hy,ite_false,D.refl,Law.const] using hp
  · rw [Law.add,Law.const,Law.mul]
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left splitBound hB)).trans
      ((show M*b x y + B*(b x y/(u-a)) = (M+B/(u-a))*b x y by ring).trans_le
        (mul_le_mul_of_nonneg_right hC hb))

theorem metricRound (d : Distance V) (ext : ∀ x y, d.D (ι x) (ι y) = D.D x y)
    (hr : 0 < r) (low : ∀ x y, x ≠ y → r ≤ D.D x y)
    (high : ∀ x y, D.D x y ≤ r*R) (hR : 1 ≤ R) :
    Rounds D ι d.D (10*R) := by
  choose f hf using exists_nearest_terminal d ι
  have unique (x y) (h : f x ≠ f y) :
      r ≤ height d ι x + d.D x y + height d ι y := by
    have a := d.tri (ι (f x)) x (ι (f y))
    rw [ext,d.symm (ι (f x)),hf] at a
    linarith [d.tri x y (ι (f y)),hf y,low _ _ h]
  apply threshold (height d ι) _ (height_lip d ι) (a := r/8) (u := r/4) (M := 2*R)
    (by positivity) (by linarith) (by positivity) (by positivity : 0 ≤ r*R) ?_ high
    (height_term d ι) (Law.atom ()) (fun _ => f)
  · intro _ t
    by_contra ne
    have a := hf (ι t)
    rw [height_term,ext] at a
    linarith [low t _ (Ne.symm ne)]
  · intro x y hx hy
    rw [Law.const]
    by_cases eq : f x = f y
    · rw [eq,D.refl]; exact mul_nonneg (by positivity) (d.pos _ _)
    have b := unique x y eq
    linarith [high (f x) (f y),mul_le_mul_of_nonneg_right (show r ≤ 2*d.D x y by linarith)
      (show 0 ≤ R by linarith)]
  · rw [show r/4-r/8 = r/8 by ring]
    field_simp
    linarith
end Round
end Gap
