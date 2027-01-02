module
public import Gap.Threshold

@[expose] public section
noncomputable section
namespace Gap
open Finset Real
open scoped Classical
namespace Proposal
variable {V T : Type} [Fintype V] [Fintype T] [Nonempty T] {D : Distance T}
  {r s R : ℝ} {p u : Law T}

omit [Nonempty T] in
theorem weak : D.test p u (Plan.W D p u) := by
  intro f lip
  exact (le_csSup (Plan.bounded D p u) ⟨f,lip,rfl⟩).trans (Plan.dual_le D p u)

omit [Nonempty T] in
theorem totalVariation (hr : 0 < r) (low : ∀ x y, x ≠ y → r ≤ D.D x y) :
    r * ∑ x, |p.w x - u.w x| ≤ 2 * Plan.W D p u := by
  let f := fun x => if u.w x ≤ p.w x then r/2 else -(r/2)
  have lip : D.Lip f := by
    intro x y
    by_cases eq : x = y
    · subst y; simp [D.refl]
    apply abs_le.mpr
    unfold f
    split_ifs <;> constructor <;> linarith [low x y eq]
  have h := (le_abs_self _).trans (weak (p := p) (u := u) f lip)
  have e : r * ∑ x, |p.w x - u.w x| = 2 * (p.avg f - u.avg f) := by
    rw [Law.avg,Law.avg,← sum_sub_distrib,mul_sum,mul_sum]
    apply sum_congr rfl
    intro x _
    unfold f
    split
    · rename_i a; rw [abs_of_nonneg (sub_nonneg.mpr a)]; ring
    · rename_i a; rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge a))]; ring
  linarith

def radialMean (D : Distance T) (p : Law T) (t : T) := p.avg fun x => D.D x t
def weight (D : Distance T) (a : ℝ) (p : Law T) (t : T) :=
  p.w t * max 0 (8*a - radialMean D p t)

omit [Nonempty T] in
theorem weightPos {a : ℝ} (t : T) : 0 ≤ weight D a p t :=
  mul_nonneg (p.pos _) (le_max_left _ _)

theorem many {a : ℝ} (cheap : D.F p < 2*a) : 4*a ≤ ∑ t, weight D a p t := by
  obtain ⟨z,hz⟩ := D.center p
  have m := p.mono (f := fun x => 8*a - (D.F p + D.D x z))
    (g := fun x => max 0 (8*a - radialMean D p x)) fun x => by
      have h := p.mono fun y => D.tri y z x
      rw [Law.add,Law.const,← hz,D.symm z x] at h
      exact (sub_le_sub_left h _).trans (le_max_right _ _)
  rw [Law.sub,Law.add,Law.const,Law.const,← hz] at m
  exact le_trans (by linarith : 4*a ≤ 8*a - (D.F p + D.F p)) m

omit [Nonempty T] in
theorem variation (hr : 0 < r) (hs : 1 ≤ s)
    (low : ∀ x y, x ≠ y → r ≤ D.D x y) :
    ∑ t, |weight D (r*s) p t - weight D (r*s) u t| ≤ 17*s*Plan.W D p u := by
  let b := Plan.W D p u
  have hb : 0 ≤ b := (Plan.dual D).pos p u |>.trans (Plan.dual_le _ _ _)
  let a := 8*(r*s)
  let m := fun v t => max 0 (a-radialMean D v t)
  have pt (t) : |weight D (r*s) p t - weight D (r*s) u t| ≤
      a * |p.w t - u.w t| + b * u.w t := by
    have lip : |radialMean D p t - radialMean D u t| ≤ b := weak _ (D.radial t)
    have d1 : |m p t - m u t| ≤ b := by
      have k := abs_le.mp lip
      unfold m
      rw [abs_le]
      rcases le_total 0 (a-radialMean D p t) with i|i <;>
        rcases le_total 0 (a-radialMean D u t) with j|j <;>
        simp only [max_eq_left i,max_eq_right i,max_eq_left j,max_eq_right j] <;> constructor <;> linarith
    have d2 : m p t ≤ a := max_le (by unfold a; positivity)
      (sub_le_self _ (p.lower fun _ => D.pos _ _))
    change |p.w t * m p t - u.w t * m u t| ≤ _
    rw [show p.w t * m p t - u.w t * m u t =
      m p t * (p.w t-u.w t) + (m p t-m u t)*u.w t by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg (u.pos t),
      abs_of_nonneg (show 0 ≤ m p t from le_max_left _ _)]
    exact add_le_add (mul_le_mul_of_nonneg_right d2 (abs_nonneg _))
      (mul_le_mul_of_nonneg_right d1 (u.pos t))
  apply (sum_le_sum (s := univ) fun t _ => pt t).trans
  rw [sum_add_distrib,← mul_sum,← mul_sum,u.total]
  have h := mul_le_mul_of_nonneg_left (totalVariation (p := p) (u := u) hr low) (show 0 ≤ s by linarith)
  change _ ≤ 17*s*b
  unfold a
  change s * _ ≤ s * (2*b) at h
  linarith [mul_le_mul_of_nonneg_right hs hb]

theorem earthRound (ι : T → V) (μ : V → Law T) (fix : ∀ t, μ (ι t) = Law.atom t)
    (hr : 0 < r) (low : ∀ x y, x ≠ y → r ≤ D.D x y)
    (high : ∀ x y, D.D x y ≤ r*R) (hR : 1 ≤ R) :
    Rounds D ι (fun x y => Plan.W D (μ x) (μ y)) (70*√R) := by
  let s := √R
  have hs : 1 ≤ s := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hR
  have sp : 0 < s := by linarith
  let a := r*s
  have ha := mul_pos hr sp
  let w := fun x => weight D a (μ x)
  obtain ⟨law,hlaw⟩ := correlated w (fun _ _ => weightPos _)
  have lift (f : {f : V → T // Valid w f}) (x) (hx : D.F (μ x) < 2*a) :
      0 < (μ x).w (f.val x) ∧ radialMean D (μ x) (f.val x) < 8*a := by
    have good := f.property x (lt_of_lt_of_le (by positivity : 0 < 4*a) (many hx))
    change 0 < weight D a (μ x) (f.val x) at good
    unfold weight at good
    constructor
    · exact pos_of_mul_pos_left good (le_max_left _ _)
    · have h := pos_of_mul_pos_right good ((μ x).pos _)
      exact sub_pos.mp ((lt_max_iff.mp h).resolve_left (lt_irrefl _))
  have zero (t) : D.F (μ (ι t)) = 0 := by
    rw [fix]
    exact le_antisymm (by simpa [D.refl] using D.atCenter (Law.atom t) t) (D.Fpos _)
  apply Round.threshold (fun x => D.F (μ x)) _ (fun x y =>
    abs_le.mpr ⟨by linarith [D.spreadDiff (D.flip (weak (D := D) (p := μ x) (u := μ y)))],
      D.spreadDiff weak⟩) (a := a) (u := 2*a) (M := 69*s) ha (by linarith)
      (by positivity) (by positivity : 0 ≤ r*R) ?_ high zero law (fun f => f.val)
  · intro f t
    have k := (lift f (ι t) (by rw [zero]; positivity)).1
    rw [fix] at k
    by_contra ne
    simp [Law.atom,Ne.symm ne] at k
  · intro x y hx hy
    let b := Plan.W D (μ x) (μ y)
    have hb : 0 ≤ b := ((Plan.dual D).pos _ _).trans (Plan.dual_le _ _ _)
    let P := fun f : {f : V → T // Valid w f} => f.val x ≠ f.val y
    have m : 4*a * law.prob P ≤ 17*s*b :=
      (mul_le_mul_of_nonneg_right (many hx) (law.prob_nonneg P)).trans
        ((hlaw x y).trans (variation hr hs low))
    have pt (f : {f : V → T // Valid w f}) :
        D.D (f.val x) (f.val y) ≤ 16*a*bit (P f) + b := by
      by_cases eq : f.val x = f.val y
      · simp [P,bit,eq,D.refl,hb]
      have h : |radialMean D (μ x) (f.val y) - radialMean D (μ y) (f.val y)| ≤ b :=
        weak _ (D.radial _)
      have t := (μ x).lower (fun z => D.tri (f.val x) z (f.val y))
      rw [Law.add] at t
      rw [show D.D (f.val x) = fun z => D.D z (f.val x) from funext (D.symm _)] at t
      rw [bit,ite_eq_left (show P f from eq),mul_one,D.symm]
      have h1 := (lift f x hx).2
      have h2 := (lift f y hy).2
      unfold radialMean at h h1 h2
      linarith [abs_le.mp h]
    apply (law.mono pt).trans
    rw [Law.add,Law.const,Law.mul]
    unfold Law.prob at m
    change _ ≤ 69*s*b
    linarith [mul_le_mul_of_nonneg_right hs hb]
  · have eq : s^2 = R := Real.sq_sqrt (by linarith)
    change 69*s + r*R/(2*a-a) ≤ 70*s
    rw [show 2*a-a = r*s by unfold a;ring,← eq]
    field_simp
    linarith
end Proposal
end Gap
