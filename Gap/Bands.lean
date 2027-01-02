module
public import Gap.Mesh
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Algebra.Order.Floor.Ring

@[expose] public section
noncomputable section
namespace Gap
namespace Round
open Finset
open scoped Classical

/-- Height `h(v) = min_{t ∈ T} δ(v, ι t)` of a point relative to the terminals. -/
def height {V T : Type} [Fintype T] [Nonempty T] (δ : Distance V) (ι : T → V) (v : V) : ℝ :=
  univ.inf' univ_nonempty fun t => δ.D v (ι t)

theorem height_nonneg {V T : Type} [Fintype T] [Nonempty T]
    (δ : Distance V) (ι : T → V) (v : V) : 0 ≤ height δ ι v := by
  obtain ⟨t, _, ht⟩ := exists_mem_eq_inf' univ_nonempty fun t => δ.D v (ι t)
  rw [height, ht]
  exact δ.pos v (ι t)

theorem height_le {V T : Type} [Fintype T] [Nonempty T]
    (δ : Distance V) (ι : T → V) (v : V) (t : T) :
    height δ ι v ≤ δ.D v (ι t) :=
  inf'_le _ (mem_univ t)

theorem exists_nearest_terminal {V T : Type} [Fintype T] [Nonempty T]
    (δ : Distance V) (ι : T → V) (v : V) :
    ∃ t : T, δ.D v (ι t) = height δ ι v := by
  obtain ⟨t, _, ht⟩ := exists_mem_eq_inf' univ_nonempty fun t => δ.D v (ι t)
  exact ⟨t, ht.symm⟩

theorem height_term {V T : Type} [Fintype T] [Nonempty T]
    (δ : Distance V) (ι : T → V) (t : T) : height δ ι (ι t) = 0 :=
  le_antisymm ((height_le δ ι (ι t) t).trans_eq (δ.refl _)) (height_nonneg δ ι (ι t))

/-- Height is 1-Lipschitz in `δ`. -/
theorem height_lip {V T : Type} [Fintype T] [Nonempty T]
    (δ : Distance V) (ι : T → V) : δ.Lip (height δ ι) := by
  intro u v
  rw [abs_le]
  constructor
  · obtain ⟨t, ht⟩ := exists_nearest_terminal δ ι u
    have h1 := height_le δ ι v t
    have h2 := δ.tri v u (ι t)
    rw [δ.symm v u] at h2
    linarith
  · obtain ⟨t, ht⟩ := exists_nearest_terminal δ ι v
    have h1 := height_le δ ι u t
    have h2 := δ.tri u v (ι t)
    linarith

/-- A height-zero point has a unique terminal at distance zero when `δ|_T ≥ D` and `D` is strict. -/
theorem height_zero_unique {V T : Type} (δ : Distance V) (D : Distance T) (ι : T → V)
    (hdom : ∀ x y, D.D x y ≤ δ.D (ι x) (ι y))
    (hpos : ∀ x y, x ≠ y → 0 < D.D x y)
    {v : V} {t₁ t₂ : T} (h₁ : δ.D v (ι t₁) = 0) (h₂ : δ.D v (ι t₂) = 0) : t₁ = t₂ := by
  by_contra hne
  have h1 := hpos t₁ t₂ hne
  have h2 := hdom t₁ t₂
  have h3 := δ.tri (ι t₁) v (ι t₂)
  rw [δ.symm (ι t₁) v] at h3
  linarith

/-- Band index `j = ⌊log₂ h(v) - θ⌋` for a point with positive height. -/
def bandIdx {V : Type} (h : V → ℝ) (θ : ℝ) (v : V) : ℤ :=
  Int.floor (Real.logb 2 (h v) - θ)

/-- Band scale `A = 2^{j + θ}` such that `A ≤ h(v) < 2 A`. -/
def bandScale {V : Type} (h : V → ℝ) (θ : ℝ) (v : V) : ℝ :=
  (2 : ℝ) ^ ((bandIdx h θ v : ℝ) + θ)

theorem bandScale_pos {V : Type} (h : V → ℝ) (θ : ℝ) (v : V) : 0 < bandScale h θ v :=
  Real.rpow_pos_of_pos (by norm_num) _

theorem bandScale_bounds {V : Type} {h : V → ℝ} {v : V} (hv : 0 < h v) (θ : ℝ) :
    bandScale h θ v ≤ h v ∧ h v < 2 * bandScale h θ v := by
  unfold bandScale bandIdx
  set j : ℤ := Int.floor (Real.logb 2 (h v) - θ)
  have hj1 : (j : ℝ) ≤ Real.logb 2 (h v) - θ := Int.floor_le _
  have hj2 : Real.logb 2 (h v) - θ < (j : ℝ) + 1 := Int.lt_floor_add_one _
  have hrpow : (2 : ℝ) ^ Real.logb 2 (h v) = h v := Real.rpow_logb (by norm_num) (by norm_num) hv
  constructor
  · rw [← hrpow]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  · have h2 : (2 : ℝ) ^ (((j : ℝ) + θ) + 1) = 2 * (2 : ℝ) ^ ((j : ℝ) + θ) := by
      rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one, mul_comm]
    rw [← h2, ← hrpow]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)

/-- `ln 2 ≥ 1/2` (from `e < 4`). -/
theorem half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have he : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
  have h1 : (1 : ℝ) < Real.log 4 := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log 4 := Real.log_lt_log (Real.exp_pos 1) he
  have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    have : (4 : ℝ) = 2 ^ (2 : ℕ) := by norm_num
    rw [this, Real.log_pow]; norm_num
  linarith

/-- If `x ≤ y < x + 1` and `θ ∈ (0, 1)`, `⌊x - θ⌋ ≠ ⌊y - θ⌋` iff `θ` lies in the open
circular arc from `fract x` to `fract y`. -/
theorem floor_sub_ne_iff {x y θ : ℝ} (hxy : x ≤ y) (hlt : y < x + 1)
    (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (_hne1 : θ ≠ Int.fract x) (hne2 : θ ≠ Int.fract y) :
    Int.floor (x - θ) ≠ Int.floor (y - θ) ↔
      (if Int.fract x + (y - x) < 1
       then Int.fract x < θ ∧ θ < Int.fract x + (y - x)
       else Int.fract x < θ ∨ θ < Int.fract x + (y - x) - 1) := by
  have hfx0 : 0 ≤ Int.fract x := Int.fract_nonneg x
  have hfx1 : Int.fract x < 1 := Int.fract_lt_one x
  have hfy0 : 0 ≤ Int.fract y := Int.fract_nonneg y
  have hfy1 : Int.fract y < 1 := Int.fract_lt_one y
  have hx : x = Int.floor x + Int.fract x := (Int.floor_add_fract x).symm
  have hy : y = Int.floor y + Int.fract y := (Int.floor_add_fract y).symm
  have hflx : Int.floor (x - θ) = if Int.fract x < θ then Int.floor x - 1 else Int.floor x := by
    split_ifs with h
    · apply Int.floor_eq_iff.mpr; push_cast; constructor <;> linarith
    · apply Int.floor_eq_iff.mpr; constructor <;> linarith
  have hfly : Int.floor (y - θ) = if Int.fract y < θ then Int.floor y - 1 else Int.floor y := by
    split_ifs with h
    · apply Int.floor_eq_iff.mpr; push_cast; constructor <;> linarith
    · apply Int.floor_eq_iff.mpr; constructor <;> linarith
  split_ifs with hcase
  · have hfl_eq : Int.floor y = Int.floor x := by
      apply Int.floor_eq_iff.mpr; constructor <;> linarith
    have hfy_eq : Int.fract y = Int.fract x + (y - x) := by
      have : (Int.floor y : ℝ) = Int.floor x := by exact_mod_cast hfl_eq
      linarith
    rw [hflx, hfly, hfl_eq, hfy_eq]
    by_cases h1 : Int.fract x < θ <;> by_cases h2 : Int.fract x + (y - x) < θ
    · simp only [h1, h2, ite_true, ne_eq, not_true_eq_false, false_iff, true_and, not_lt]
      linarith
    · simp only [h1, h2, ite_true, ite_false, true_and]
      exact ⟨fun _ => lt_of_le_of_ne (not_lt.mp h2) (by rw [← hfy_eq]; exact hne2), fun _ => by omega⟩
    · exfalso; linarith
    · simp only [h1, h2, ite_false, ne_eq, not_true_eq_false, false_and]
  · push Not at hcase
    have hfl_eq : Int.floor y = Int.floor x + 1 := by
      apply Int.floor_eq_iff.mpr; push_cast; constructor <;> linarith
    have hfy_eq : Int.fract y = Int.fract x + (y - x) - 1 := by
      have : (Int.floor y : ℝ) = Int.floor x + 1 := by exact_mod_cast hfl_eq
      linarith
    rw [hflx, hfly, hfl_eq, hfy_eq]
    by_cases h1 : Int.fract x < θ <;> by_cases h2 : Int.fract x + (y - x) - 1 < θ
    · simp only [h1, h2, ite_true, true_or, iff_true]; omega
    · exfalso; linarith
    · simp only [h1, h2, ite_false, ite_true, false_or]
      constructor
      · intro h; exfalso; apply h; omega
      · intro hc; linarith
    · simp only [h1, h2, ite_false, false_or]
      constructor
      · intro _; exact lt_of_le_of_ne (not_lt.mp h2) (by rw [← hfy_eq]; exact hne2)
      · intro _; omega

/-- Lemma 2.1 (`lem:band`, Combining bands):
Given a per-shift random rounding rule fixing zero-height points, with conditional mean
movement `≤ B A` in each band `[A, 2A)` (`B ≥ 1`) and conditional expected image distance
`≤ B b` for same-band pairs at distance `b < A`, averaging over the shift yields a finite
random assignment `R` fixing all terminals with `E[D(R(v), R(w))] ≤ 12 B δ(v, w)`. -/
theorem lem_band {V T : Type} [Fintype V] [Fintype T] [Nonempty T]
    (δ : Distance V) (D : Distance T) (ι : T → V)
    (hdom : ∀ x y, D.D x y ≤ δ.D (ι x) (ι y))
    (hpos : ∀ x y, x ≠ y → 0 < D.D x y)
    (B : ℝ) (hB : 1 ≤ B)
    (Ω : ℝ → Type) [∀ θ, Fintype (Ω θ)]
    (law : ∀ θ, Law (Ω θ))
    (R : ∀ θ, Ω θ → V → T)
    (hzero : ∀ θ ω v, height δ ι v = 0 → δ.D v (ι (R θ ω v)) = 0)
    (hmove : ∀ θ v, 0 < height δ ι v →
      (law θ).avg (fun ω => δ.D v (ι (R θ ω v))) ≤ B * bandScale (height δ ι) θ v)
    (hpair : ∀ θ v w, 0 < height δ ι v → 0 < height δ ι w →
      bandIdx (height δ ι) θ v = bandIdx (height δ ι) θ w →
      δ.D v w < bandScale (height δ ι) θ v →
      (law θ).avg (fun ω => D.D (R θ ω v) (R θ ω w)) ≤ B * δ.D v w) :
    ∃ (Γ : Type) (_ : Fintype Γ) (μ : Law Γ) (assign : Γ → V → T),
      (∀ γ t, assign γ (ι t) = t) ∧
      (∀ v w, μ.avg (fun γ => D.D (assign γ v) (assign γ w)) ≤ 12 * B * δ.D v w) := by
  let h := height δ ι
  let pts : Finset ℝ := univ.image (fun v : V => Int.fract (Real.logb 2 (h v)))
  let M := IntervalMesh.build 0 1 zero_lt_one pts
  let Γ := Σ i : Fin M.n, Ω (M.midPt i)
  let μ : Law Γ :=
    { w := fun γ => (M.uniformLaw zero_lt_one).w γ.1 * (law (M.midPt γ.1)).w γ.2
      pos := fun γ => mul_nonneg ((M.uniformLaw zero_lt_one).pos γ.1) ((law _).pos γ.2)
      total := by
        rw [Fintype.sum_sigma]
        have hinner : ∀ i : Fin M.n,
            ∑ x : Ω (M.midPt i), (M.uniformLaw zero_lt_one).w i * (law (M.midPt i)).w x =
              (M.uniformLaw zero_lt_one).w i := fun i => by
          rw [← mul_sum, (law (M.midPt i)).total, mul_one]
        simp_rw [hinner]
        exact (M.uniformLaw zero_lt_one).total }
  let assign : Γ → V → T := fun γ v => R (M.midPt γ.1) γ.2 v
  refine ⟨Γ, inferInstance, μ, assign, ?_, ?_⟩
  · intro γ t
    have hz : δ.D (ι t) (ι (assign γ (ι t))) = 0 := hzero _ _ _ (height_term δ ι t)
    exact (height_zero_unique δ D ι hdom hpos (δ.refl (ι t)) hz).symm
  · intro v w
    have havg : μ.avg (fun γ => D.D (assign γ v) (assign γ w)) =
        (M.uniformLaw zero_lt_one).avg fun i =>
          (law (M.midPt i)).avg fun ω => D.D (R (M.midPt i) ω v) (R (M.midPt i) ω w) := by
      unfold Law.avg
      change ∑ γ : Γ, (M.uniformLaw zero_lt_one).w γ.1 * (law (M.midPt γ.1)).w γ.2 *
            D.D (R (M.midPt γ.1) γ.2 v) (R (M.midPt γ.1) γ.2 w) =
          ∑ i : Fin M.n, (M.uniformLaw zero_lt_one).w i *
            ∑ ω : Ω (M.midPt i), (law (M.midPt i)).w ω * D.D (R (M.midPt i) ω v) (R (M.midPt i) ω w)
      rw [Fintype.sum_sigma]
      simp only [mul_sum, mul_assoc]
    rw [havg]
    suffices hsym : ∀ u₁ u₂ : V, h u₁ ≤ h u₂ →
        (M.uniformLaw zero_lt_one).avg (fun i =>
          (law (M.midPt i)).avg fun ω => D.D (R (M.midPt i) ω u₁) (R (M.midPt i) ω u₂)) ≤
        12 * B * δ.D u₁ u₂ by
      rcases le_total (h v) (h w) with hvw | hwv
      · exact hsym v w hvw
      · have := hsym w v hwv
        simp_rw [D.symm, δ.symm w v] at this
        exact this
    intro u₁ u₂ hu
    let b := δ.D u₁ u₂
    have hb0 : 0 ≤ b := δ.pos u₁ u₂
    have hlip : h u₂ ≤ h u₁ + b := by
      have := (abs_le.mp (height_lip δ ι u₂ u₁)).2
      rw [δ.symm u₂ u₁] at this
      linarith
    have hmov_all : ∀ (θ : ℝ) (u : V),
        (law θ).avg (fun ω => δ.D u (ι (R θ ω u))) ≤ B * h u := by
      intro θ u
      by_cases h0 : h u = 0
      · have heq : (law θ).avg (fun ω => δ.D u (ι (R θ ω u))) = 0 := by
          trans (law θ).avg (fun _ => 0)
          · apply congrArg; funext ω; exact hzero θ ω u h0
          · exact Law.const _ 0
        rw [heq, h0, mul_zero]
      · have hpos_u : 0 < h u := lt_of_le_of_ne (height_nonneg δ ι u) (Ne.symm h0)
        exact (hmove θ u hpos_u).trans
          (mul_le_mul_of_nonneg_left (bandScale_bounds hpos_u θ).1 (by linarith))
    have htri_all : ∀ θ : ℝ,
        (law θ).avg (fun ω => D.D (R θ ω u₁) (R θ ω u₂)) ≤ B * h u₁ + b + B * h u₂ := by
      intro θ
      calc (law θ).avg (fun ω => D.D (R θ ω u₁) (R θ ω u₂))
          ≤ (law θ).avg (fun ω => δ.D u₁ (ι (R θ ω u₁)) + b + δ.D u₂ (ι (R θ ω u₂))) := by
            apply (law θ).mono; intro ω
            have h1 := hdom (R θ ω u₁) (R θ ω u₂)
            have h2 := δ.tri (ι (R θ ω u₁)) u₁ (ι (R θ ω u₂))
            have h3 := δ.tri u₁ u₂ (ι (R θ ω u₂))
            rw [δ.symm (ι (R θ ω u₁)) u₁] at h2
            linarith
        _ = (law θ).avg (fun ω => δ.D u₁ (ι (R θ ω u₁))) + b +
              (law θ).avg (fun ω => δ.D u₂ (ι (R θ ω u₂))) := by
            simp only [Law.add, Law.const]
        _ ≤ B * h u₁ + b + B * h u₂ := by linarith [hmov_all θ u₁, hmov_all θ u₂]
    by_cases hsmall : h u₁ ≤ b
    · apply (M.uniformLaw zero_lt_one).upper
      intro i
      have h1 := htri_all (M.midPt i)
      nlinarith
    push Not at hsmall
    have hu1_pos : 0 < h u₁ := lt_of_le_of_lt hb0 hsmall
    have hu2_pos : 0 < h u₂ := lt_of_lt_of_le hu1_pos hu
    have hstep : ∀ i : Fin M.n,
        (law (M.midPt i)).avg (fun ω => D.D (R (M.midPt i) ω u₁) (R (M.midPt i) ω u₂)) ≤
        3 * B * b + 4 * B * h u₁ * bit (bandIdx h (M.midPt i) u₁ ≠ bandIdx h (M.midPt i) u₂) := by
      intro i
      set θ := M.midPt i
      by_cases hsame : bandIdx h θ u₁ = bandIdx h θ u₂
      · have hbit : bit (bandIdx h θ u₁ ≠ bandIdx h θ u₂) = 0 := by
          unfold bit; simp [hsame]
        rw [hbit, mul_zero, add_zero]
        by_cases hltA : b < bandScale h θ u₁
        · have := hpair θ u₁ u₂ hu1_pos hu2_pos hsame hltA
          nlinarith
        · push Not at hltA
          have hsc : bandScale h θ u₂ = bandScale h θ u₁ := by simp [bandScale, hsame]
          have h1 : (law θ).avg (fun ω => δ.D u₁ (ι (R θ ω u₁))) ≤ B * bandScale h θ u₁ :=
            hmove θ u₁ hu1_pos
          have h2 : (law θ).avg (fun ω => δ.D u₂ (ι (R θ ω u₂))) ≤ B * bandScale h θ u₁ := by
            rw [← hsc]; exact hmove θ u₂ hu2_pos
          have h3 : (law θ).avg (fun ω => D.D (R θ ω u₁) (R θ ω u₂)) ≤
              (law θ).avg (fun ω => δ.D u₁ (ι (R θ ω u₁))) + b +
              (law θ).avg (fun ω => δ.D u₂ (ι (R θ ω u₂))) := by
            rw [← Law.const (law θ) b, ← Law.add, ← Law.add]
            apply (law θ).mono; intro ω
            have d1 := hdom (R θ ω u₁) (R θ ω u₂)
            have d2 := δ.tri (ι (R θ ω u₁)) u₁ (ι (R θ ω u₂))
            have d3 := δ.tri u₁ u₂ (ι (R θ ω u₂))
            rw [δ.symm (ι (R θ ω u₁)) u₁] at d2
            linarith
          nlinarith
      · have hbit : bit (bandIdx h θ u₁ ≠ bandIdx h θ u₂) = 1 := by
          unfold bit; simp [hsame]
        rw [hbit, mul_one]
        have := htri_all θ
        nlinarith
    let x := Real.logb 2 (h u₁)
    let y := Real.logb 2 (h u₂)
    have hxy : x ≤ y := Real.logb_le_logb_of_le (by norm_num) hu1_pos hu
    have hlt1 : y < x + 1 := by
      have h2u : h u₂ < 2 * h u₁ := by linarith
      have : y - x = Real.logb 2 (h u₂ / h u₁) :=
        (Real.logb_div hu2_pos.ne' hu1_pos.ne').symm
      have hlt2 : h u₂ / h u₁ < 2 := (div_lt_iff₀ hu1_pos).mpr h2u
      have hlog : Real.logb 2 (h u₂ / h u₁) < Real.logb 2 2 :=
        Real.logb_lt_logb (by norm_num) (div_pos hu2_pos hu1_pos) hlt2
      rw [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] at hlog
      linarith
    have hpts1 : Int.fract x ∈ pts := mem_image_of_mem _ (mem_univ u₁)
    have hpts2 : Int.fract y ∈ pts := mem_image_of_mem _ (mem_univ u₂)
    have hprob : (M.uniformLaw zero_lt_one).prob
        (fun i => bandIdx h (M.midPt i) u₁ ≠ bandIdx h (M.midPt i) u₂) ≤ y - x := by
      have hpoint : ∀ i : Fin M.n,
          (bandIdx h (M.midPt i) u₁ ≠ bandIdx h (M.midPt i) u₂) ↔
          (if Int.fract x + (y - x) < 1
           then Int.fract x < M.midPt i ∧ M.midPt i < Int.fract x + (y - x)
           else Int.fract x < M.midPt i ∨ M.midPt i < Int.fract x + (y - x) - 1) := by
        intro i
        have h0 : 0 < M.midPt i := lt_of_le_of_lt (M.a_le_lo i) (M.lo_lt_midPt i)
        have h1 : M.midPt i < 1 := lt_of_lt_of_le (M.midPt_lt_hi i) (M.hi_le_b i)
        have hne1 : M.midPt i ≠ Int.fract x := by
          rcases M.no_pt_inside hpts1 i with hle | hge
          · exact (lt_of_le_of_lt hle (M.lo_lt_midPt i)).ne'
          · exact (lt_of_lt_of_le (M.midPt_lt_hi i) hge).ne
        have hne2 : M.midPt i ≠ Int.fract y := by
          rcases M.no_pt_inside hpts2 i with hle | hge
          · exact (lt_of_le_of_lt hle (M.lo_lt_midPt i)).ne'
          · exact (lt_of_lt_of_le (M.midPt_lt_hi i) hge).ne
        exact floor_sub_ne_iff hxy hlt1 h0 h1 hne1 hne2
      have hpeq : (M.uniformLaw zero_lt_one).prob
            (fun i => bandIdx h (M.midPt i) u₁ ≠ bandIdx h (M.midPt i) u₂) =
          (M.uniformLaw zero_lt_one).prob (fun i =>
            if Int.fract x + (y - x) < 1
            then Int.fract x < M.midPt i ∧ M.midPt i < Int.fract x + (y - x)
            else Int.fract x < M.midPt i ∨ M.midPt i < Int.fract x + (y - x) - 1) := by
        unfold Law.prob; congr 1; funext i; dsimp only; rw [hpoint i]
      rw [hpeq]
      by_cases hcase : Int.fract x + (y - x) < 1
      · simp only [hcase, ite_true]
        have hfy : Int.fract y = Int.fract x + (y - x) := by
          have hfl : Int.floor y = Int.floor x := by
            apply Int.floor_eq_iff.mpr
            have := Int.floor_add_fract x
            have := Int.fract_nonneg x
            constructor <;> linarith
          have hx' := Int.floor_add_fract x
          have hy' := Int.floor_add_fract y
          have : (Int.floor y : ℝ) = Int.floor x := by exact_mod_cast hfl
          linarith
        rw [← hfy]
        have hle := M.uniformLaw_prob_between zero_lt_one (u := Int.fract x) (v := Int.fract y)
          (by linarith) hpts1 hpts2
        linarith
      · simp only [hcase, ite_false]
        push Not at hcase
        have hfy : Int.fract y = Int.fract x + (y - x) - 1 := by
          have hfl : Int.floor y = Int.floor x + 1 := by
            apply Int.floor_eq_iff.mpr
            have := Int.floor_add_fract x
            have := Int.fract_lt_one x
            push_cast; constructor <;> linarith
          have hx' := Int.floor_add_fract x
          have hy' := Int.floor_add_fract y
          have : (Int.floor y : ℝ) = Int.floor x + 1 := by exact_mod_cast hfl
          linarith
        rw [← hfy]
        have h1 : (M.uniformLaw zero_lt_one).prob
            (fun i => Int.fract x < M.midPt i ∨ M.midPt i < Int.fract y) ≤
            (M.uniformLaw zero_lt_one).prob (fun i => Int.fract x < M.midPt i ∧ M.midPt i < 1) +
            (M.uniformLaw zero_lt_one).prob (fun i => 0 < M.midPt i ∧ M.midPt i < Int.fract y) := by
          calc (M.uniformLaw zero_lt_one).prob (fun i => Int.fract x < M.midPt i ∨ M.midPt i < Int.fract y)
              ≤ (M.uniformLaw zero_lt_one).prob (fun i => Int.fract x < M.midPt i) +
                (M.uniformLaw zero_lt_one).prob (fun i => M.midPt i < Int.fract y) :=
                  Law.prob_or_le _ _ _
            _ ≤ _ := add_le_add
                  (Law.prob_mono _ fun i hi => ⟨hi, lt_of_lt_of_le (M.midPt_lt_hi i) (M.hi_le_b i)⟩)
                  (Law.prob_mono _ fun i hi => ⟨lt_of_le_of_lt (M.a_le_lo i) (M.lo_lt_midPt i), hi⟩)
        have hb1 : (M.uniformLaw zero_lt_one).prob (fun i => Int.fract x < M.midPt i ∧ M.midPt i < 1) ≤
            1 - Int.fract x := by
          rw [Law.prob, Law.avg]
          have hs : ∀ i : Fin M.n, (M.uniformLaw zero_lt_one).w i * bit (Int.fract x < M.midPt i ∧ M.midPt i < 1) =
              if Int.fract x ≤ M.lo i ∧ M.hi i ≤ 1 then M.hi i - M.lo i else 0 := by
            intro i
            have hiff : (Int.fract x < M.midPt i ∧ M.midPt i < 1) ↔ (Int.fract x ≤ M.lo i ∧ M.hi i ≤ 1) := by
              constructor
              · rintro ⟨ha, _⟩
                refine ⟨?_, M.hi_le_b i⟩
                rcases M.no_pt_inside hpts1 i with hle | hge
                · exact hle
                · linarith [M.midPt_lt_hi i]
              · rintro ⟨ha, _⟩
                exact ⟨lt_of_le_of_lt ha (M.lo_lt_midPt i), lt_of_lt_of_le (M.midPt_lt_hi i) (M.hi_le_b i)⟩
            unfold bit IntervalMesh.uniformLaw
            simp only [hiff, sub_zero, div_one]; split <;> ring
          simp_rw [hs]
          have hle := M.sum_subinterval_le (fun t => t) monotone_id (Int.fract_lt_one x).le
            (fun i => Int.fract x ≤ M.lo i ∧ M.hi i ≤ 1) (fun _ h => h)
          calc ∑ i : Fin M.n, (if Int.fract x ≤ M.lo i ∧ M.hi i ≤ 1 then M.hi i - M.lo i else 0)
              = ∑ i : Fin M.n, (@ite ℝ (Int.fract x ≤ M.lo i ∧ M.hi i ≤ 1) (Classical.propDecidable _) (M.hi i - M.lo i) 0) := by
                apply sum_congr rfl; intro i _; by_cases h : Int.fract x ≤ M.lo i ∧ M.hi i ≤ 1 <;> simp [h]
            _ ≤ 1 - Int.fract x := hle
        have hb2 : (M.uniformLaw zero_lt_one).prob (fun i => 0 < M.midPt i ∧ M.midPt i < Int.fract y) ≤
            Int.fract y - 0 := by
          rw [Law.prob, Law.avg]
          have hs : ∀ i : Fin M.n, (M.uniformLaw zero_lt_one).w i * bit (0 < M.midPt i ∧ M.midPt i < Int.fract y) =
              if 0 ≤ M.lo i ∧ M.hi i ≤ Int.fract y then M.hi i - M.lo i else 0 := by
            intro i
            have hiff : (0 < M.midPt i ∧ M.midPt i < Int.fract y) ↔ (0 ≤ M.lo i ∧ M.hi i ≤ Int.fract y) := by
              constructor
              · rintro ⟨_, hb⟩
                refine ⟨M.a_le_lo i, ?_⟩
                rcases M.no_pt_inside hpts2 i with hle | hge
                · linarith [M.lo_lt_midPt i]
                · exact hge
              · rintro ⟨_, hb⟩
                exact ⟨lt_of_le_of_lt (M.a_le_lo i) (M.lo_lt_midPt i), lt_of_lt_of_le (M.midPt_lt_hi i) hb⟩
            unfold bit IntervalMesh.uniformLaw
            simp only [hiff, sub_zero, div_one]; split <;> ring
          simp_rw [hs]
          have hle := M.sum_subinterval_le (fun t => t) monotone_id (Int.fract_nonneg y)
            (fun i => 0 ≤ M.lo i ∧ M.hi i ≤ Int.fract y) (fun _ h => h)
          calc ∑ i : Fin M.n, (if 0 ≤ M.lo i ∧ M.hi i ≤ Int.fract y then M.hi i - M.lo i else 0)
              = ∑ i : Fin M.n, (@ite ℝ (0 ≤ M.lo i ∧ M.hi i ≤ Int.fract y) (Classical.propDecidable _) (M.hi i - M.lo i) 0) := by
                apply sum_congr rfl; intro i _; by_cases h : 0 ≤ M.lo i ∧ M.hi i ≤ Int.fract y <;> simp [h]
            _ ≤ Int.fract y - 0 := hle
        linarith
    have hyx_le : y - x ≤ 2 * b / h u₁ := by
      have hdiv : y - x = Real.log (h u₂ / h u₁) / Real.log 2 := by
        rw [show y - x = Real.logb 2 (h u₂ / h u₁) from (Real.logb_div hu2_pos.ne' hu1_pos.ne').symm,
          Real.logb]
      rw [hdiv]
      have hlog : Real.log (h u₂ / h u₁) ≤ b / h u₁ := by
        have h1 := Real.log_le_sub_one_of_pos (div_pos hu2_pos hu1_pos)
        have h2 : h u₂ / h u₁ - 1 ≤ b / h u₁ := by
          rw [div_sub_one hu1_pos.ne']
          exact div_le_div_of_nonneg_right (by linarith) hu1_pos.le
        linarith
      have hln2 := half_le_log_two
      have hln2_pos : 0 < Real.log 2 := by linarith
      calc Real.log (h u₂ / h u₁) / Real.log 2
          ≤ (b / h u₁) / Real.log 2 := div_le_div_of_nonneg_right hlog hln2_pos.le
        _ ≤ (b / h u₁) / (1 / 2) := div_le_div_of_nonneg_left (div_nonneg hb0 hu1_pos.le) (by norm_num) hln2
        _ = 2 * b / h u₁ := by ring
    calc (M.uniformLaw zero_lt_one).avg (fun i =>
            (law (M.midPt i)).avg fun ω => D.D (R (M.midPt i) ω u₁) (R (M.midPt i) ω u₂))
        ≤ (M.uniformLaw zero_lt_one).avg (fun i =>
            3 * B * b + 4 * B * h u₁ * bit (bandIdx h (M.midPt i) u₁ ≠ bandIdx h (M.midPt i) u₂)) :=
          (M.uniformLaw zero_lt_one).mono hstep
      _ = 3 * B * b + 4 * B * h u₁ *
            (M.uniformLaw zero_lt_one).prob (fun i => bandIdx h (M.midPt i) u₁ ≠ bandIdx h (M.midPt i) u₂) := by
          rw [Law.add, Law.const, Law.mul, Law.prob]
      _ ≤ 3 * B * b + 4 * B * h u₁ * (2 * b / h u₁) := by
          have h4 : 0 ≤ 4 * B * h u₁ := by positivity
          linarith [mul_le_mul_of_nonneg_left (hprob.trans hyx_le) h4]
      _ = 11 * B * b := by field_simp [hu1_pos.ne']; ring
      _ ≤ 12 * B * b := by nlinarith


end Round
end Gap
