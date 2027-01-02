module
public import Gap.Radius
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Algebra.Order.Floor.Ring

@[expose] public section
noncomputable section
namespace Gap
namespace Round
open Finset
open scoped Classical

/-! ### Quantitative coefficient bound and Eq. `(eq:general)`: `I ≤ O(F(k)) P` -/

/-- For `z ≥ 0`, `J = max(2, log₂(2 + z))`, and `N ≤ C_n (1 + z) (1 + J)`,
both coefficients in Lemma 2.2 are `O(F(z))`. -/
theorem local_choice_coeff_bound {z c : ℝ} (hz : 0 ≤ z) (hc : 2 ≤ c)
    {C_n : ℝ} (hCn : 1 ≤ C_n) {N : ℕ} (hN : 1 ≤ N)
    (hN_le : (N : ℝ) ≤ C_n * (1 + z) * (1 + max 2 (Real.logb 2 (2 + z)))) :
    let J := max 2 (Real.logb 2 (2 + z))
    c * (J - 1) / Real.log J ≤ 4 * c * F z ∧
    (3 / Real.log J) * (1 + Real.log (2 * (N : ℝ))) ≤ 36 * (1 + Real.log C_n) * F z := by
  intro J
  have hu : 1 ≤ Real.logb 2 (2 + z) := logb_two_ge_one (by linarith)
  have hJ2 : 2 ≤ J := le_max_left _ _
  have hJpos : 0 < J := by linarith
  have hlogJ : 0 < Real.log J := Real.log_pos (by linarith)
  have hln2 : (1 / 2 : ℝ) ≤ Real.log 2 := half_le_log_two
  have hln2_lt : Real.log 2 < 1 := by
    have h2e : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    calc Real.log 2 < Real.log (Real.exp 1) := Real.log_lt_log (by norm_num) h2e
      _ = 1 := Real.log_exp 1
  have hJ_over_log : J / Real.log J ≤ 4 * F z := by
    have hF1 : 1 ≤ F z := F_ge_one hz
    by_cases hsmall : Real.logb 2 (2 + z) ≤ 2
    · have hJeq : J = 2 := max_eq_left hsmall
      rw [hJeq]
      calc (2 : ℝ) / Real.log 2 ≤ 2 / (1 / 2) :=
            div_le_div_of_nonneg_left (by norm_num) (by norm_num) hln2
        _ = 4 := by norm_num
        _ ≤ 4 * F z := by linarith
    · push Not at hsmall
      have hJeq : J = Real.logb 2 (2 + z) := max_eq_right hsmall.le
      rw [hJeq]
      set u := Real.logb 2 (2 + z)
      have hlogu_pos : 0 < Real.log u := Real.log_pos (by linarith)
      have hden : Real.logb 2 (2 + u) ≤ 4 * Real.log u := by
        have h2u : 2 + u ≤ 2 * u := by linarith
        have hlog2u : Real.log (2 + u) ≤ Real.log (2 * u) := Real.log_le_log (by linarith) h2u
        rw [Real.log_mul (by norm_num) (by linarith)] at hlog2u
        have hlogu : Real.log 2 ≤ Real.log u := Real.log_le_log (by norm_num) hsmall.le
        have hnum : Real.log (2 + u) ≤ 2 * Real.log u := by linarith
        rw [Real.logb]
        calc Real.log (2 + u) / Real.log 2
            ≤ (2 * Real.log u) / (1 / 2) :=
              div_le_div₀ (by linarith) hnum (by norm_num) hln2
          _ = 4 * Real.log u := by ring
      have hden_pos : 0 < Real.logb 2 (2 + u) := lt_of_lt_of_le zero_lt_one (logb_two_ge_one (by linarith))
      have hdiv : u / Real.log u ≤ 4 * (u / Real.logb 2 (2 + u)) := by
        rw [mul_div_assoc', div_le_div_iff₀ hlogu_pos hden_pos]
        nlinarith
      have hFdef : F z = 1 + u / Real.logb 2 (2 + u) := rfl
      linarith
  constructor
  · calc c * (J - 1) / Real.log J
        ≤ c * J / Real.log J := by
          apply div_le_div_of_nonneg_right _ hlogJ.le
          nlinarith
      _ = c * (J / Real.log J) := by ring
      _ ≤ c * (4 * F z) := mul_le_mul_of_nonneg_left hJ_over_log (by linarith)
      _ = 4 * c * F z := by ring
  · have hlogCn : 0 ≤ Real.log C_n := Real.log_nonneg hCn
    have h1z : 1 + z ≤ 2 + z := by linarith
    have hlog_1z : Real.log (1 + z) ≤ J := by
      have h1 : Real.log (1 + z) ≤ Real.log (2 + z) := Real.log_le_log (by linarith) h1z
      have h2 : Real.log (2 + z) = Real.log 2 * Real.logb 2 (2 + z) := by
        rw [Real.logb]; field_simp [(by linarith : Real.log 2 ≠ 0)]
      have h3 : Real.logb 2 (2 + z) ≤ J := le_max_right _ _
      nlinarith
    have hlog_1J : Real.log (1 + J) ≤ J := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + J by linarith)
      linarith
    have h2N_le : 2 * (N : ℝ) ≤ 2 * C_n * (1 + z) * (1 + J) := by linarith
    have hlog2N : Real.log (2 * (N : ℝ)) ≤ Real.log 2 + Real.log C_n + J + J := by
      calc Real.log (2 * (N : ℝ))
          ≤ Real.log (2 * C_n * (1 + z) * (1 + J)) :=
            Real.log_le_log (by positivity) h2N_le
        _ = Real.log 2 + Real.log C_n + Real.log (1 + z) + Real.log (1 + J) := by
            rw [Real.log_mul (by positivity) (by positivity),
              Real.log_mul (by positivity) (by positivity),
              Real.log_mul (by positivity) (by positivity)]
        _ ≤ Real.log 2 + Real.log C_n + J + J := by linarith
    have hnum : 1 + Real.log (2 * (N : ℝ)) ≤ 3 * (1 + Real.log C_n) * J := by
      have h12 : 1 + Real.log 2 ≤ J := by linarith
      nlinarith
    calc (3 / Real.log J) * (1 + Real.log (2 * (N : ℝ)))
        ≤ (3 / Real.log J) * (3 * (1 + Real.log C_n) * J) :=
          mul_le_mul_of_nonneg_left hnum (by positivity)
      _ = 9 * (1 + Real.log C_n) * (J / Real.log J) := by ring
      _ ≤ 9 * (1 + Real.log C_n) * (4 * F z) :=
          mul_le_mul_of_nonneg_left hJ_over_log (by positivity)
      _ = 36 * (1 + Real.log C_n) * F z := by ring

/-- Product of finitely many finite probability laws. -/
def piLaw {ι : Type} [DecidableEq ι] [Fintype ι] (Ω : ι → Type) [∀ i, Fintype (Ω i)]
    (μ : ∀ i, Law (Ω i)) : Law (∀ i, Ω i) where
  w ω := ∏ i, (μ i).w (ω i)
  pos ω := prod_nonneg fun i _ => (μ i).pos (ω i)
  total := by rw [← Fintype.prod_sum]; exact prod_eq_one fun i _ => (μ i).total

/-- Helper: product of finitely many finite probability laws preserves single-coordinate expectations. -/
theorem piLaw_marginal {ι : Type} [DecidableEq ι] [Fintype ι] (Ω : ι → Type) [∀ i, Fintype (Ω i)]
    (μ : ∀ i, Law (Ω i)) (i₀ : ι) (g : Ω i₀ → ℝ) :
    (piLaw Ω μ).avg (fun ω => g (ω i₀)) = (μ i₀).avg g := by
  simp only [Law.avg, piLaw]
  let Ff : ∀ i, Ω i → ℝ := fun i x => if h : i = i₀ then (μ i).w x * g (h ▸ x) else (μ i).w x
  have hfact : ∀ ω : ∀ i, Ω i, (∏ i, (μ i).w (ω i)) * g (ω i₀) = ∏ i, Ff i (ω i) := by
    intro ω
    rw [← Finset.mul_prod_erase univ (fun i => (μ i).w (ω i)) (mem_univ i₀),
      ← Finset.mul_prod_erase univ (fun i => Ff i (ω i)) (mem_univ i₀)]
    have h1 : Ff i₀ (ω i₀) = (μ i₀).w (ω i₀) * g (ω i₀) := by simp [Ff]
    have h2 : ∏ i ∈ univ.erase i₀, Ff i (ω i) = ∏ i ∈ univ.erase i₀, (μ i).w (ω i) :=
      prod_congr rfl fun i hi => by simp [Ff, (mem_erase.mp hi).1]
    rw [h1, h2]; ring
  simp_rw [hfact]
  rw [← Fintype.prod_sum Ff, ← Finset.mul_prod_erase univ _ (mem_univ i₀)]
  have hother : ∏ i ∈ univ.erase i₀, ∑ x : Ω i, Ff i x = 1 := by
    apply prod_eq_one; intro i hi
    have hne : i ≠ i₀ := (mem_erase.mp hi).1
    simp only [Ff, hne, dite_false]
    exact (μ i).total
  rw [hother, mul_one]
  simp [Ff]


/-- Uniform rounding for an arbitrary extending distance on a finite vertex set. -/
theorem general {V T : Type} [Fintype V] [Fintype T] [Nonempty T]
    (ρ : Distance V) (D : Distance T) (ι : T → V)
    (hρ : ∀ x y, ρ.D (ι x) (ι y) = D.D x y)
    (strict : ∀ x y, x ≠ y → 0 < D.D x y) :
    ∃ (Γ : Type) (_ : Fintype Γ) (μ : Law Γ) (assign : Γ → V → T),
      (∀ γ t, assign γ (ι t) = t) ∧
      (∀ v w, μ.avg (fun γ => D.D (assign γ v) (assign γ w)) ≤
        432 * F (Fintype.card T) * ρ.D v w) := by
  let k : ℕ := Fintype.card T
  have hk1 : 1 ≤ k := Fintype.card_pos
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := by positivity
  let J : ℝ := max 2 (Real.logb 2 (2 + (k : ℝ)))
  have hJ2 : 2 ≤ J := le_max_left _ _
  have hcoeff := local_choice_coeff_bound hk0 (c := 2) le_rfl (C_n := 1) le_rfl hk1
    (by nlinarith [show (2 : ℝ) ≤ J from hJ2])
  let B : ℝ := 36 * F (k : ℝ)
  have hB1 : 1 ≤ B := by linarith [F_ge_one hk0]
  let bandSet (θ : ℝ) (j : ℤ) : Finset V :=
    univ.filter fun v => 0 < height ρ ι v ∧ bandIdx (height ρ ι) θ v = j
  have hband_choice : ∀ θ : ℝ, ∀ j : ℤ,
      ∃ (Ω : Type) (_ : Fintype Ω) (μ : Law Ω) (R : Ω → V → T),
        (∀ v ∈ bandSet θ j, μ.avg (fun ω => ρ.D v (ι (R ω v))) ≤
          B * (2 : ℝ) ^ ((j : ℝ) + θ)) ∧
        (∀ v ∈ bandSet θ j, ∀ w ∈ bandSet θ j, ρ.D v w < (2 : ℝ) ^ ((j : ℝ) + θ) →
          μ.avg (fun ω => D.D (R ω v) (R ω w)) ≤ B * ρ.D v w) := by
    intro θ j
    let A : ℝ := (2 : ℝ) ^ ((j : ℝ) + θ)
    have hA : 0 < A := Real.rpow_pos_of_pos (by norm_num) _
    obtain ⟨Ω, hF, μ, R, _, hmov, hpair⟩ := lem_choice ρ D ι
      (fun x y => (hρ x y).ge) hA le_rfl hJ2 (bandSet θ j) univ univ_nonempty k hk1
      (fun v hv => by
        obtain ⟨hpos_v, hj_v⟩ := (mem_filter.mp hv).2
        obtain ⟨t, ht⟩ := exists_nearest_terminal ρ ι v
        have hlt2 := (bandScale_bounds hpos_v θ).2
        have hsc : bandScale (height ρ ι) θ v = A := by simp [bandScale, hj_v, A]
        rw [hsc] at hlt2
        exact ⟨t, mem_univ t, by linarith⟩)
      (fun v _ => (card_le_card (filter_subset _ _)).trans_eq (by simp [k]))
    refine ⟨Ω, hF, μ, R, ?_, ?_⟩
    · intro v hv
      have h1 := hmov v hv
      have h2 : 2 * A * (J - 1) / Real.log J = A * (2 * (J - 1) / Real.log J) := by ring
      rw [h2] at h1
      have h3 : 2 * (J - 1) / Real.log J ≤ B := by
        have := hcoeff.1
        dsimp only [B, J] at *; linarith [F_pos hk0]
      nlinarith [hA]
    · intro v hv w hw hltA
      have h1 := hpair v hv w hw hltA
      have h2 : (3 * ρ.D v w / Real.log J) * (1 + Real.log (2 * (k : ℝ))) =
          ((3 / Real.log J) * (1 + Real.log (2 * (k : ℝ)))) * ρ.D v w := by ring
      rw [h2] at h1
      have h3 : (3 / Real.log J) * (1 + Real.log (2 * (k : ℝ))) ≤ B := by
        have := hcoeff.2
        simp only [Real.log_one, add_zero] at this
        dsimp only [B, J] at *; linarith [F_pos hk0]
      exact h1.trans (mul_le_mul_of_nonneg_right h3 (ρ.pos v w))
  let usedBands (θ : ℝ) : Finset ℤ :=
    (univ.filter fun v : V => 0 < height ρ ι v).image (bandIdx (height ρ ι) θ)
  have hshift : ∀ θ : ℝ, ∃ (Ω : Type) (_ : Fintype Ω) (μ : Law Ω) (R : Ω → V → T),
      (∀ ω v, height ρ ι v = 0 → ρ.D v (ι (R ω v)) = 0) ∧
      (∀ v, 0 < height ρ ι v →
        μ.avg (fun ω => ρ.D v (ι (R ω v))) ≤ B * bandScale (height ρ ι) θ v) ∧
      (∀ v w, 0 < height ρ ι v → 0 < height ρ ι w →
        bandIdx (height ρ ι) θ v = bandIdx (height ρ ι) θ w →
        ρ.D v w < bandScale (height ρ ι) θ v →
        μ.avg (fun ω => D.D (R ω v) (R ω w)) ≤ B * ρ.D v w) := by
    intro θ
    choose ΩB hFB μB RB hmovB hpairB using hband_choice θ
    let _ : ∀ j : { j : ℤ // j ∈ usedBands θ }, Fintype (ΩB j.1) := fun j => hFB j.1
    let Ωtot := ∀ j : { j : ℤ // j ∈ usedBands θ }, ΩB j.1
    let μtot : Law Ωtot := piLaw (fun j : { j : ℤ // j ∈ usedBands θ } => ΩB j.1) (fun j => μB j.1)
    let Rtot : Ωtot → V → T := fun ω v =>
      if hv : 0 < height ρ ι v then
        let jv : { j : ℤ // j ∈ usedBands θ } :=
          ⟨bandIdx (height ρ ι) θ v, mem_image.mpr ⟨v, mem_filter.mpr ⟨mem_univ _, hv⟩, rfl⟩⟩
        RB jv.1 (ω jv) v
      else
        (exists_nearest_terminal ρ ι v).choose
    refine ⟨Ωtot, inferInstance, μtot, Rtot, ?_, ?_, ?_⟩
    · intro ω v hz
      have hnot : ¬ (0 < height ρ ι v) := by linarith
      simp only [Rtot, hnot, dite_false]
      exact (exists_nearest_terminal ρ ι v).choose_spec.trans hz
    · intro v hv
      let jv : { j : ℤ // j ∈ usedBands θ } :=
        ⟨bandIdx (height ρ ι) θ v, mem_image.mpr ⟨v, mem_filter.mpr ⟨mem_univ _, hv⟩, rfl⟩⟩
      have hEq : μtot.avg (fun ω => ρ.D v (ι (Rtot ω v))) =
          (μB jv.1).avg (fun x => ρ.D v (ι (RB jv.1 x v))) := by
        have hfun : (fun ω : Ωtot => ρ.D v (ι (Rtot ω v))) =
            fun ω : Ωtot => (fun x => ρ.D v (ι (RB jv.1 x v))) (ω jv) := by
          funext ω; simp [Rtot, hv, jv]
        rw [hfun]
        dsimp only [μtot]
        exact piLaw_marginal (fun j : { j : ℤ // j ∈ usedBands θ } => ΩB j.1)
          (fun j => μB j.1) jv (fun x => ρ.D v (ι (RB jv.1 x v)))
      rw [hEq]
      exact hmovB jv.1 v (mem_filter.mpr ⟨mem_univ _, hv, rfl⟩)
    · intro v w hv hw hsame hltA
      let jv : { j : ℤ // j ∈ usedBands θ } :=
        ⟨bandIdx (height ρ ι) θ v, mem_image.mpr ⟨v, mem_filter.mpr ⟨mem_univ _, hv⟩, rfl⟩⟩
      let jw : { j : ℤ // j ∈ usedBands θ } :=
        ⟨bandIdx (height ρ ι) θ w, mem_image.mpr ⟨w, mem_filter.mpr ⟨mem_univ _, hw⟩, rfl⟩⟩
      have hjw_eq : jw = jv := Subtype.ext hsame.symm
      have hEq : μtot.avg (fun ω => D.D (Rtot ω v) (Rtot ω w)) =
          (μB jv.1).avg (fun x => D.D (RB jv.1 x v) (RB jv.1 x w)) := by
        have hfun : (fun ω : Ωtot => D.D (Rtot ω v) (Rtot ω w)) =
            fun ω : Ωtot => (fun x => D.D (RB jv.1 x v) (RB jv.1 x w)) (ω jv) := by
          funext ω
          have hv' : Rtot ω v = RB jv.1 (ω jv) v := by simp [Rtot, hv, jv]
          have hw' : Rtot ω w = RB jv.1 (ω jv) w := by
            have h0 : Rtot ω w = RB jw.1 (ω jw) w := by simp [Rtot, hw, jw]
            rw [h0, hjw_eq]
          rw [hv', hw']
        rw [hfun]
        dsimp only [μtot]
        exact piLaw_marginal (fun j : { j : ℤ // j ∈ usedBands θ } => ΩB j.1)
          (fun j => μB j.1) jv (fun x => D.D (RB jv.1 x v) (RB jv.1 x w))
      rw [hEq]
      exact hpairB jv.1 v (mem_filter.mpr ⟨mem_univ _, hv, rfl⟩) w
        (mem_filter.mpr ⟨mem_univ _, hw, hsame.symm⟩) hltA
  choose ΩS hFS μS RS hzS hmS hpS using hshift
  let _ : ∀ θ, Fintype (ΩS θ) := hFS
  obtain ⟨Γ, hFΓ, μΓ, assign, hfix, hdist⟩ :=
    lem_band ρ D ι (fun x y => (hρ x y).ge) strict B hB1 ΩS μS RS hzS hmS hpS

  refine ⟨Γ,hFΓ,μΓ,assign,hfix,fun v w => (hdist v w).trans_eq ?_⟩
  unfold B
  ring

end Round
end Gap
