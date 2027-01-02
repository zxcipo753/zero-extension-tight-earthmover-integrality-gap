module
public import Gap.Bands
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Algebra.Order.Floor.Ring

@[expose] public section
noncomputable section
namespace Gap
namespace Round
open Finset
open scoped Classical

/-- Harmonic sum bound `∑_{i=0}^{s-1} 1/(i+1) ≤ 1 + ln s` for `s ≥ 1`. -/
theorem harmonic_le_one_add_log (s : ℕ) (hs : 1 ≤ s) :
    ∑ i : Fin s, (1 : ℝ) / ((i.1 : ℝ) + 1) ≤ 1 + Real.log (s : ℝ) := by
  induction s with
  | zero => omega
  | succ m ih =>
    rcases m with _ | m
    · simp
    · rw [Fin.sum_univ_castSucc]
      have hrec := ih (by omega)
      simp only [Fin.val_castSucc, Fin.val_last]
      have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hm2 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
      have hlog := Real.log_le_sub_one_of_pos (div_pos hm1 hm2)
      rw [Real.log_div hm1.ne' hm2.ne'] at hlog
      have hstep : (1 : ℝ) / ((m : ℝ) + 2) ≤ Real.log ((m : ℝ) + 2) - Real.log ((m : ℝ) + 1) := by
        have : ((m : ℝ) + 1) / ((m : ℝ) + 2) - 1 = -((1 : ℝ) / ((m : ℝ) + 2)) := by
          field_simp [hm2.ne']; ring
        linarith
      have hcast1 : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
      have hcast2 : ((m + 1 + 1 : ℕ) : ℝ) = (m : ℝ) + 2 := by push_cast; ring
      have hcast3 : (((m + 1 : ℕ) : ℝ) + 1) = (m : ℝ) + 2 := by push_cast; ring
      rw [hcast1] at hrec
      rw [hcast2, hcast3]
      linarith

/-- In a uniform random permutation of `L`, each element of a nonempty subset `E ⊆ L`
is the unique `π`-minimum of `E` with exact probability `1 / E.card`. -/
theorem perm_min_prob {L : Type} [DecidableEq L] [Fintype L] [Nonempty L]
    (e : L ≃ Fin (Fintype.card L)) (E : Finset L) (x : L) (hx : x ∈ E) :
    (Law.uniform (Equiv.Perm L)).prob (fun π => ∀ y ∈ E, (e (π x)).1 ≤ (e (π y)).1) =
      1 / (E.card : ℝ) := by
  let isMin : L → Equiv.Perm L → Prop := fun z π => ∀ y ∈ E, (e (π z)).1 ≤ (e (π y)).1
  have hsame : ∀ z ∈ E,
      (univ.filter (isMin z)).card = (univ.filter (isMin x)).card := by
    intro z hz
    apply Finset.card_bij (fun π _ => π * Equiv.swap x z)
    · intro π hπ
      rw [mem_filter] at hπ ⊢
      refine ⟨mem_univ _, fun y hy => ?_⟩
      by_cases hyx : y = x
      · subst hyx; simp [Equiv.Perm.mul_apply]
      · by_cases hyz : y = z
        · subst hyz; simpa [Equiv.Perm.mul_apply] using hπ.2 x hx
        · simpa [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hyx hyz] using hπ.2 y hy
    · intro π₁ _ π₂ _ heq
      exact mul_right_cancel heq
    · intro σ hσ
      refine ⟨σ * Equiv.swap x z, ?_, by simp [mul_assoc]⟩
      rw [mem_filter] at hσ ⊢
      refine ⟨mem_univ _, fun y hy => ?_⟩
      by_cases hyx : y = x
      · subst hyx; simpa [Equiv.Perm.mul_apply] using hσ.2 z hz
      · by_cases hyz : y = z
        · subst hyz; simp [Equiv.Perm.mul_apply]
        · simpa [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hyx hyz] using hσ.2 y hy
  have hpart : ∑ z ∈ E, (univ.filter (isMin z)).card = Fintype.card (Equiv.Perm L) := by
    rw [← card_biUnion]
    · congr 1
      ext π
      simp only [mem_biUnion, mem_filter, mem_univ, true_and, iff_true]
      obtain ⟨z, hz, hmin⟩ := Finset.exists_min_image E (fun y => (e (π y)).1) ⟨x, hx⟩
      exact ⟨z, hz, hmin⟩
    · intro z₁ hz₁ z₂ hz₂ hne
      change Disjoint (univ.filter (isMin z₁)) (univ.filter (isMin z₂))
      rw [Finset.disjoint_left]
      intro π h1 h2
      have a1 := (mem_filter.mp h1).2 z₂ hz₂
      have a2 := (mem_filter.mp h2).2 z₁ hz₁
      have heq : (e (π z₁)).1 = (e (π z₂)).1 := le_antisymm a1 a2
      exact hne (π.injective (e.injective (Fin.ext heq)))
  have hmul : E.card * (univ.filter (isMin x)).card = Fintype.card (Equiv.Perm L) := by
    calc E.card * (univ.filter (isMin x)).card
        = ∑ _z ∈ E, (univ.filter (isMin x)).card := by simp [smul_eq_mul]
      _ = ∑ z ∈ E, (univ.filter (isMin z)).card := sum_congr rfl fun z hz => (hsame z hz).symm
      _ = Fintype.card (Equiv.Perm L) := hpart
  have hprob : (Law.uniform (Equiv.Perm L)).prob (fun π => ∀ y ∈ E, (e (π x)).1 ≤ (e (π y)).1) =
      ((univ.filter (isMin x)).card : ℝ) / Fintype.card (Equiv.Perm L) := by
    rw [Law.uniform_prob]
    congr 1; exact_mod_cast (show (univ.filter fun π : Equiv.Perm L => ∀ y ∈ E, (e (π x)).1 ≤ (e (π y)).1).card =
      (univ.filter (isMin x)).card by apply congrArg Finset.card; ext π; simp [isMin])
  rw [hprob]
  have hEpos : (0 : ℝ) < E.card := by exact_mod_cast Finset.card_pos.mpr ⟨x, hx⟩
  have hPpos : (0 : ℝ) < Fintype.card (Equiv.Perm L) := by exact_mod_cast Fintype.card_pos
  have hmulR : (E.card : ℝ) * ((univ.filter (isMin x)).card : ℝ) =
      (Fintype.card (Equiv.Perm L) : ℝ) := by exact_mod_cast hmul
  field_simp [hEpos.ne', hPpos.ne']
  linarith

/-- Helper: log-uniform straddle integral bound on an `IntervalMesh`. -/
theorem logUniform_straddle_le {a b : ℝ} {pts : Finset ℝ} (M : IntervalMesh a b pts)
    (ha : 0 < a) (hab : a < b) {d₁ d₂ : ℝ} (hd : d₁ ≤ d₂) (hd₂ : d₂ ∈ pts) :
    (M.logUniformLaw ha hab).avg (fun i => 3 * M.lo i * bit (d₁ ≤ M.lo i ∧ M.lo i < d₂)) ≤
      3 * (d₂ - d₁) / Real.log (b / a) := by
  have hlog_pos : 0 < Real.log (b / a) := Real.log_pos ((one_lt_div ha).mpr hab)
  rw [Law.avg]
  calc ∑ i : Fin M.n, (M.logUniformLaw ha hab).w i * (3 * M.lo i * bit (d₁ ≤ M.lo i ∧ M.lo i < d₂))
      ≤ ∑ i : Fin M.n, (if d₁ ≤ M.lo i ∧ M.hi i ≤ d₂ then M.hi i - M.lo i else 0) *
          (3 / Real.log (b / a)) := by
        apply sum_le_sum; intro i _
        by_cases hcond : d₁ ≤ M.lo i ∧ M.lo i < d₂
        · have hhi_le : M.hi i ≤ d₂ := by
            rcases M.no_pt_inside hd₂ i with hle | hge
            · linarith
            · exact hge
          have hbox : d₁ ≤ M.lo i ∧ M.hi i ≤ d₂ := ⟨hcond.1, hhi_le⟩
          simp only [hcond.1, hcond.2, hbox.2, and_self, bit, ite_true, mul_one]
          have hstep := M.logUniformLaw_lo_mul_w_le ha hab i
          calc (M.logUniformLaw ha hab).w i * (3 * M.lo i)
              = 3 * ((M.logUniformLaw ha hab).w i * M.lo i) := by ring
            _ ≤ 3 * ((M.hi i - M.lo i) / Real.log (b / a)) := mul_le_mul_of_nonneg_left hstep (by norm_num)
            _ = (M.hi i - M.lo i) * (3 / Real.log (b / a)) := by ring
        · simp only [hcond, bit, ite_false, mul_zero]
          split_ifs
          · exact mul_nonneg (sub_nonneg.mpr (M.lo_lt_hi i).le) (by positivity)
          · simp
    _ = (∑ i : Fin M.n, (if d₁ ≤ M.lo i ∧ M.hi i ≤ d₂ then M.hi i - M.lo i else 0)) *
          (3 / Real.log (b / a)) := by rw [← sum_mul]
    _ ≤ (d₂ - d₁) * (3 / Real.log (b / a)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have hsub := M.sum_subinterval_le (fun z => z) monotone_id hd
          (fun i => d₁ ≤ M.lo i ∧ M.hi i ≤ d₂) fun _ h => h
        calc ∑ i : Fin M.n, (if d₁ ≤ M.lo i ∧ M.hi i ≤ d₂ then M.hi i - M.lo i else 0)
            = ∑ i : Fin M.n, (@ite ℝ (d₁ ≤ M.lo i ∧ M.hi i ≤ d₂) (Classical.propDecidable _) (M.hi i - M.lo i) 0) := by
              apply sum_congr rfl; intro i _; by_cases h : d₁ ≤ M.lo i ∧ M.hi i ≤ d₂ <;> simp [h]
          _ ≤ d₂ - d₁ := hsub
    _ = 3 * (d₂ - d₁) / Real.log (b / a) := by ring

/-- Helper: fixed-radius expected split distance over a uniform permutation of `LType`. -/
theorem perm_radius_split_le {V T LType : Type} [DecidableEq LType] [Fintype LType] [Nonempty LType]
    (δ : Distance V) (D : Distance T) (ι : T → V) (val : LType → T)
    (hdom : ∀ x y, D.D x y ≤ δ.D (ι x) (ι y))
    (eL : LType ≃ Fin (Fintype.card LType))
    (v w : V) (u : ℝ) (hu : δ.D v w ≤ u)
    (Cand : Finset LType)
    (sortedList : List LType)
    (hmem_sort : ∀ t, t ∈ sortedList ↔ t ∈ Cand)
    (hnd : sortedList.Nodup)
    (hpw : sortedList.Pairwise fun x y => min (δ.D v (ι (val x))) (δ.D w (ι (val x))) ≤
        min (δ.D v (ι (val y))) (δ.D w (ι (val y))))
    (hsub : (univ.filter fun t : LType => δ.D v (ι (val t)) ≤ u ∨ δ.D w (ι (val t)) ≤ u) ⊆ Cand)
    (Rv Rw : Equiv.Perm LType → LType)
    (hRv : ∀ π, δ.D v (ι (val (Rv π))) ≤ u ∧
        ∀ y : LType, δ.D v (ι (val y)) ≤ u → (eL (π (Rv π))).1 ≤ (eL (π y)).1)
    (hRw : ∀ π, δ.D w (ι (val (Rw π))) ≤ u ∧
        ∀ y : LType, δ.D w (ι (val y)) ≤ u → (eL (π (Rw π))).1 ≤ (eL (π y)).1) :
    (Law.uniform (Equiv.Perm LType)).avg (fun π => D.D (val (Rv π)) (val (Rw π))) ≤
      3 * u * ∑ idx : Fin sortedList.length,
        bit (min (δ.D v (ι (val sortedList[idx.1]))) (δ.D w (ι (val sortedList[idx.1]))) ≤ u ∧
             u < max (δ.D v (ι (val sortedList[idx.1]))) (δ.D w (ι (val sortedList[idx.1])))) *
        (1 / ((idx.1 : ℝ) + 1)) := by
  let U : Finset LType := univ.filter fun t : LType => δ.D v (ι (val t)) ≤ u ∨ δ.D w (ι (val t)) ≤ u
  have hu0 : 0 ≤ u := (δ.pos v w).trans hu
  have hU_ne : U.Nonempty := ⟨Rv 1, mem_filter.mpr ⟨mem_univ _, Or.inl (hRv 1).1⟩⟩
  let key (t : LType) : ℝ := min (δ.D v (ι (val t))) (δ.D w (ι (val t)))
  let mx (t : LType) : ℝ := max (δ.D v (ι (val t))) (δ.D w (ι (val t)))
  have hpt : ∀ π : Equiv.Perm LType,
      D.D (val (Rv π)) (val (Rw π)) ≤
        3 * u * ∑ idx : Fin sortedList.length,
          bit ((key sortedList[idx.1] ≤ u ∧ u < mx sortedList[idx.1]) ∧
               (∀ y ∈ U, (eL (π sortedList[idx.1])).1 ≤ (eL (π y)).1)) := by
    intro π
    by_cases heq : Rv π = Rw π
    · rw [heq, D.refl]
      exact mul_nonneg (by linarith) (sum_nonneg fun _ _ => bit_nonneg _)
    · have hdist : D.D (val (Rv π)) (val (Rw π)) ≤ 3 * u := by
        have d1 := hdom (val (Rv π)) (val (Rw π))
        have d2 := δ.tri (ι (val (Rv π))) v (ι (val (Rw π)))
        have d3 := δ.tri v w (ι (val (Rw π)))
        rw [δ.symm (ι (val (Rv π))) v] at d2
        linarith [(hRv π).1, (hRw π).1, hu]
      obtain ⟨tstar, htstarU, hminU⟩ := Finset.exists_min_image U (fun t => (eL (π t)).1) hU_ne
      have hexcl : ¬ (δ.D v (ι (val tstar)) ≤ u ∧ δ.D w (ι (val tstar)) ≤ u) := by
        rintro ⟨h1, h2⟩
        have eqv : Rv π = tstar := by
          have a1 := (hRv π).2 tstar h1
          have a2 := hminU (Rv π) (mem_filter.mpr ⟨mem_univ _, Or.inl (hRv π).1⟩)
          exact π.injective (eL.injective (Fin.ext (le_antisymm a1 a2)))
        have eqw : Rw π = tstar := by
          have a1 := (hRw π).2 tstar h2
          have a2 := hminU (Rw π) (mem_filter.mpr ⟨mem_univ _, Or.inr (hRw π).1⟩)
          exact π.injective (eL.injective (Fin.ext (le_antisymm a1 a2)))
        exact heq (eqv.trans eqw.symm)
      have hstraddle : key tstar ≤ u ∧ u < mx tstar := by
        rcases (mem_filter.mp htstarU).2 with h1 | h2
        · have h2' : u < δ.D w (ι (val tstar)) := not_le.mp fun h => hexcl ⟨h1, h⟩
          exact ⟨(min_le_left _ _).trans h1, lt_of_lt_of_le h2' (le_max_right _ _)⟩
        · have h1' : u < δ.D v (ι (val tstar)) := not_le.mp fun h => hexcl ⟨h, h2⟩
          exact ⟨(min_le_right _ _).trans h2, lt_of_lt_of_le h1' (le_max_left _ _)⟩
      have htstar_mem : tstar ∈ sortedList := (hmem_sort tstar).mpr (hsub htstarU)
      obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp htstar_mem
      have hterm : (1 : ℝ) ≤ ∑ idx : Fin sortedList.length,
          bit ((key sortedList[idx.1] ≤ u ∧ u < mx sortedList[idx.1]) ∧
               (∀ y ∈ U, (eL (π sortedList[idx.1])).1 ≤ (eL (π y)).1)) := by
        have hsingle := Finset.single_le_sum (s := (univ : Finset (Fin sortedList.length)))
          (f := fun idx : Fin sortedList.length =>
            bit ((key sortedList[idx.1] ≤ u ∧ u < mx sortedList[idx.1]) ∧
                 (∀ y ∈ U, (eL (π sortedList[idx.1])).1 ≤ (eL (π y)).1)))
          (fun _ _ => bit_nonneg _) (mem_univ ⟨k, hk⟩)
        have h1 : bit ((key sortedList[k] ≤ u ∧ u < mx sortedList[k]) ∧
               (∀ y ∈ U, (eL (π sortedList[k])).1 ≤ (eL (π y)).1)) = 1 := by
          rw [hget]; unfold bit; split_ifs with h
          · rfl
          · exact (h ⟨hstraddle, hminU⟩).elim
        linarith
      nlinarith
  calc (Law.uniform (Equiv.Perm LType)).avg (fun π => D.D (val (Rv π)) (val (Rw π)))
      ≤ (Law.uniform (Equiv.Perm LType)).avg (fun π => 3 * u * ∑ idx : Fin sortedList.length,
          bit ((key sortedList[idx.1] ≤ u ∧ u < mx sortedList[idx.1]) ∧
               (∀ y ∈ U, (eL (π sortedList[idx.1])).1 ≤ (eL (π y)).1))) :=
        (Law.uniform _).mono hpt
    _ = 3 * u * ∑ idx : Fin sortedList.length,
          (Law.uniform (Equiv.Perm LType)).prob (fun π =>
            (key sortedList[idx.1] ≤ u ∧ u < mx sortedList[idx.1]) ∧
            (∀ y ∈ U, (eL (π sortedList[idx.1])).1 ≤ (eL (π y)).1)) := by
        rw [Law.mul, Law.sums]; rfl
    _ ≤ 3 * u * ∑ idx : Fin sortedList.length,
          bit (key sortedList[idx.1] ≤ u ∧ u < mx sortedList[idx.1]) *
          (1 / ((idx.1 : ℝ) + 1)) := by
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        apply sum_le_sum; intro idx _
        by_cases hstr : key sortedList[idx.1] ≤ u ∧ u < mx sortedList[idx.1]
        · have hcard_le : idx.1 + 1 ≤ U.card := by
            let pref : Finset (Fin sortedList.length) := univ.filter fun j => j.1 ≤ idx.1
            have hpref_card : pref.card = idx.1 + 1 := by
              have : pref = (Finset.range (idx.1 + 1)).attach.image
                  (fun j => ⟨j.1, lt_of_lt_of_le (Finset.mem_range.mp j.2) idx.isLt⟩) := by
                ext j; simp only [pref, mem_filter, mem_univ, true_and, mem_image, mem_attach,
                  Subtype.exists, mem_range]
                constructor
                · intro h; exact ⟨j.1, by omega, rfl⟩
                · rintro ⟨a, ha, rfl⟩; dsimp only; omega
              rw [this, card_image_of_injective _ (fun a b h => Subtype.ext (congrArg Fin.val h)),
                card_attach, card_range]
            rw [← hpref_card]
            apply Finset.card_le_card_of_injOn (fun j => sortedList[j.1])
            · intro j hj
              have hjle : j.1 ≤ idx.1 := (mem_filter.mp hj).2
              have hkj : key sortedList[j.1] ≤ key sortedList[idx.1] := by
                rcases eq_or_lt_of_le hjle with heq | hlt'
                · simp [heq]
                · exact List.pairwise_iff_getElem.mp hpw j.1 idx.1 j.isLt idx.isLt hlt'
              exact mem_filter.mpr ⟨mem_univ _, min_le_iff.mp (hkj.trans hstr.1)⟩
            · intro j₁ _ j₂ _ heq
              exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp heq)
          have hmemU : sortedList[idx.1] ∈ U :=
            mem_filter.mpr ⟨mem_univ _, min_le_iff.mp hstr.1⟩
          simp only [hstr, true_and, bit, ite_true, one_mul]
          rw [perm_min_prob eL U _ hmemU]
          exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hcard_le)
        · simp only [hstr, false_and, bit, ite_false, zero_mul]
          have : (Law.uniform (Equiv.Perm LType)).prob (fun _ => False) = 0 := by
            simp [Law.prob, bit]
          rw [this]

/-- Lemma 2.2 (`lem:choice`, Local choice):
In a band `[A, 2A)`, given a list `L` of terminals covering `S` within `c A` (`c ≥ 2`)
and having at most `N` entries within `(c J + 2) A` of each point of `S` (`J ≥ 2`, `1 ≤ N`),
there is a finite random assignment `R` mapping `S` into `L` with:
- mean movement `E[δ(v, ι(R(v)))] ≤ c A (J - 1) / ln J` for all `v ∈ S`, and
- expected image distance `E[D(R(v), R(w))] ≤ (3 b / ln J) (1 + ln(2 N))` for all `v, w ∈ S`
  with `b = δ(v, w) < A`. -/
theorem lem_choice {V T : Type} [Fintype V] [Fintype T] [Nonempty T]
    (δ : Distance V) (D : Distance T) (ι : T → V)
    (hdom : ∀ x y, D.D x y ≤ δ.D (ι x) (ι y))
    {A c J : ℝ} (hA : 0 < A) (hc : 2 ≤ c) (hJ : 2 ≤ J)
    (S : Finset V) (L : Finset T) (hL : L.Nonempty)
    (N : ℕ) (hN : 1 ≤ N)
    (hcover : ∀ v ∈ S, ∃ t ∈ L, δ.D v (ι t) ≤ c * A)
    (hlocal : ∀ v ∈ S, (L.filter fun t => δ.D v (ι t) ≤ (c * J + 2) * A).card ≤ N) :
    ∃ (Ω : Type) (_ : Fintype Ω) (μ : Law Ω) (R : Ω → V → T),
      (∀ ω v, v ∈ S → R ω v ∈ L) ∧
      (∀ v ∈ S, μ.avg (fun ω => δ.D v (ι (R ω v))) ≤ c * A * (J - 1) / Real.log J) ∧
      (∀ v ∈ S, ∀ w ∈ S, δ.D v w < A →
        μ.avg (fun ω => D.D (R ω v) (R ω w)) ≤
          (3 * δ.D v w / Real.log J) * (1 + Real.log (2 * (N : ℝ)))) := by
  have hcA : 0 < c * A := by positivity
  have hlt : c * A < c * J * A := by nlinarith
  have hlogJ : 0 < Real.log J := Real.log_pos (by linarith)
  have hdiv_eq : c * J * A / (c * A) = J := by field_simp [hcA.ne']
  let pts : Finset ℝ := (S ×ˢ L).image fun vt => δ.D vt.1 (ι vt.2)
  obtain ⟨M, hM⟩ : ∃ M : IntervalMesh (c * A) (c * J * A) pts, M = IntervalMesh.build (c * A) (c * J * A) hlt pts :=
    ⟨_, rfl⟩
  clear hM
  let LType := { t : T // t ∈ L }
  have : Nonempty LType := ⟨⟨hL.choose, hL.choose_spec⟩⟩
  obtain ⟨eL⟩ : Nonempty (LType ≃ Fin (Fintype.card LType)) := ⟨Fintype.equivFin LType⟩
  let Ω := Equiv.Perm LType × Fin M.n
  let μ : Law Ω := (Law.uniform (Equiv.Perm LType)).prod (M.logUniformLaw hcA hlt)
  let t₀ : LType := ⟨hL.choose, hL.choose_spec⟩
  let elig (v : V) (u : ℝ) : Finset LType := univ.filter fun t : LType => δ.D v (ι t.1) ≤ u
  have helig_ne : ∀ v ∈ S, ∀ i : Fin M.n, (elig v (M.lo i)).Nonempty := by
    intro v hv i
    obtain ⟨t, htL, htd⟩ := hcover v hv
    exact ⟨⟨t, htL⟩, mem_filter.mpr ⟨mem_univ _, htd.trans (M.a_le_lo i)⟩⟩
  have hex_Rsub : ∃ Rsub : Ω → V → LType,
      ∀ ω v, v ∈ S →
        δ.D v (ι (Rsub ω v).1) ≤ M.lo ω.2 ∧
        ∀ y : LType, δ.D v (ι y.1) ≤ M.lo ω.2 → (eL (ω.1 (Rsub ω v))).1 ≤ (eL (ω.1 y)).1 := by
    refine ⟨fun ω v => if hv : (elig v (M.lo ω.2)).Nonempty then
      (Finset.exists_min_image (elig v (M.lo ω.2)) (fun t => (eL (ω.1 t)).1) hv).choose else t₀,
      fun ω v hv => ?_⟩
    have hne := helig_ne v hv ω.2
    have hspec := (Finset.exists_min_image (elig v (M.lo ω.2)) (fun t => (eL (ω.1 t)).1) hne).choose_spec
    simp only [hne, dite_true]
    exact ⟨(mem_filter.mp hspec.1).2, fun y hy => hspec.2 y (mem_filter.mpr ⟨mem_univ _, hy⟩)⟩
  obtain ⟨Rsub, hRsub_spec⟩ := hex_Rsub
  let R : Ω → V → T := fun ω v => (Rsub ω v).1
  refine ⟨Ω, inferInstance, μ, R, ?_, ?_, ?_⟩
  · intro ω v _; exact (Rsub ω v).2
  · intro v hv
    calc μ.avg (fun ω => δ.D v (ι (R ω v)))
        ≤ μ.avg (fun ω => M.lo ω.2) := μ.mono fun ω => (hRsub_spec ω v hv).1
      _ = (M.logUniformLaw hcA hlt).avg M.lo := by
          dsimp only [μ]; rw [Law.prod_avg]; simp [Law.const]
      _ ≤ (c * J * A - c * A) / Real.log (c * J * A / (c * A)) := M.logUniformLaw_avg_lo_le hcA hlt
      _ = c * A * (J - 1) / Real.log J := by rw [hdiv_eq]; ring
  · intro v hv w hw hb
    let b := δ.D v w
    let Cand : Finset LType := univ.filter fun t : LType =>
      δ.D v (ι t.1) ≤ (c * J + 2) * A ∨ δ.D w (ι t.1) ≤ (c * J + 2) * A
    have hCand_card : Cand.card ≤ 2 * N := by
      let C1 : Finset LType := univ.filter fun t : LType => δ.D v (ι t.1) ≤ (c * J + 2) * A
      let C2 : Finset LType := univ.filter fun t : LType => δ.D w (ι t.1) ≤ (c * J + 2) * A
      have hsub : Cand ⊆ C1 ∪ C2 := by
        intro t ht
        rcases (mem_filter.mp ht).2 with h1 | h2
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h1⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h2⟩)
      have hc1 : C1.card ≤ N := by
        have heq : C1.card = (L.filter fun t => δ.D v (ι t) ≤ (c * J + 2) * A).card := by
          apply Finset.card_bij (fun t _ => t.1)
          · intro t ht; exact mem_filter.mpr ⟨t.2, (mem_filter.mp ht).2⟩
          · intro _ _ _ _ h; exact Subtype.ext h
          · intro t ht; exact ⟨⟨t, (mem_filter.mp ht).1⟩, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ht).2⟩, rfl⟩
        rw [heq]; exact hlocal v hv
      have hc2 : C2.card ≤ N := by
        have heq : C2.card = (L.filter fun t => δ.D w (ι t) ≤ (c * J + 2) * A).card := by
          apply Finset.card_bij (fun t _ => t.1)
          · intro t ht; exact mem_filter.mpr ⟨t.2, (mem_filter.mp ht).2⟩
          · intro _ _ _ _ h; exact Subtype.ext h
          · intro t ht; exact ⟨⟨t, (mem_filter.mp ht).1⟩, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ht).2⟩, rfl⟩
        rw [heq]; exact hlocal w hw
      calc Cand.card ≤ (C1 ∪ C2).card := card_le_card hsub
        _ ≤ C1.card + C2.card := card_union_le C1 C2
        _ ≤ N + N := Nat.add_le_add hc1 hc2
        _ = 2 * N := by omega
    let key (t : LType) : ℝ := min (δ.D v (ι t.1)) (δ.D w (ι t.1))
    let r (x y : LType) : Prop := key x < key y ∨ (key x = key y ∧ (eL x).1 ≤ (eL y).1)
    have : IsTrans LType r := ⟨fun x y z h1 h2 => by
      rcases h1 with h1 | ⟨e1, h1⟩ <;> rcases h2 with h2 | ⟨e2, h2⟩
      · exact Or.inl (h1.trans h2)
      · exact Or.inl (e2 ▸ h1)
      · exact Or.inl (e1.symm ▸ h2)
      · exact Or.inr ⟨e1.trans e2, h1.trans h2⟩⟩
    have : Std.Antisymm r := ⟨fun x y h1 h2 => by
      rcases h1 with h1 | ⟨e1, h1⟩
      · rcases h2 with h2 | ⟨e2, _⟩
        · exact (lt_asymm h1 h2).elim
        · exact (h1.ne e2.symm).elim
      · rcases h2 with h2 | ⟨_, h2⟩
        · exact (h2.ne e1.symm).elim
        · exact eL.injective (Fin.ext (le_antisymm h1 h2))⟩
    have : Std.Total r := ⟨fun x y => by
      rcases lt_trichotomy (key x) (key y) with h | h | h
      · exact Or.inl (Or.inl h)
      · rcases le_total (eL x).1 (eL y).1 with hle | hle
        · exact Or.inl (Or.inr ⟨h, hle⟩)
        · exact Or.inr (Or.inr ⟨h.symm, hle⟩)
      · exact Or.inr (Or.inl h)⟩
    obtain ⟨sortedList, hlen, hmem_sort, hnd, hpw_key⟩ :
        ∃ sortedList : List LType,
          sortedList.length = Cand.card ∧
          (∀ t, t ∈ sortedList ↔ t ∈ Cand) ∧
          sortedList.Nodup ∧
          sortedList.Pairwise (fun x y => key x ≤ key y) :=
      ⟨Cand.sort r, Finset.length_sort r, fun _ => Finset.mem_sort r, Finset.sort_nodup Cand r,
        (Finset.pairwise_sort Cand r).imp fun {x y} h => by
          rcases h with h | ⟨h, _⟩
          · exact h.le
          · exact h.le⟩
    have hinner : ∀ i : Fin M.n,
        (Law.uniform (Equiv.Perm LType)).avg (fun π => D.D (R (π, i) v) (R (π, i) w)) ≤
          3 * M.lo i * ∑ idx : Fin sortedList.length,
            bit (key sortedList[idx.1] ≤ M.lo i ∧
                 M.lo i < max (δ.D v (ι sortedList[idx.1].1)) (δ.D w (ι sortedList[idx.1].1))) *
            (1 / ((idx.1 : ℝ) + 1)) := by
      intro i
      exact perm_radius_split_le δ D ι Subtype.val hdom eL v w (M.lo i)
        (by nlinarith [M.a_le_lo i]) Cand sortedList hmem_sort hnd hpw_key
        (fun t ht => by
          apply mem_filter.mpr; refine ⟨mem_univ _, ?_⟩
          have hle := (M.lo_lt_hi i).le.trans (M.hi_le_b i)
          rcases (mem_filter.mp ht).2 with h1 | h2
          · exact Or.inl (h1.trans (by nlinarith))
          · exact Or.inr (h2.trans (by nlinarith)))
        (fun π => Rsub (π, i) v) (fun π => Rsub (π, i) w)
        (fun π => hRsub_spec (π, i) v hv) (fun π => hRsub_spec (π, i) w hw)
    calc μ.avg (fun ω => D.D (R ω v) (R ω w))
        = (M.logUniformLaw hcA hlt).avg (fun i =>
            (Law.uniform (Equiv.Perm LType)).avg fun π => D.D (R (π, i) v) (R (π, i) w)) := by
          rw [Law.prod_avg, Law.commute]
      _ ≤ (M.logUniformLaw hcA hlt).avg (fun i =>
            3 * M.lo i * ∑ idx : Fin sortedList.length,
              bit (key sortedList[idx.1] ≤ M.lo i ∧
                   M.lo i < max (δ.D v (ι sortedList[idx.1].1)) (δ.D w (ι sortedList[idx.1].1))) *
              (1 / ((idx.1 : ℝ) + 1))) :=
          (M.logUniformLaw hcA hlt).mono hinner
      _ = ∑ idx : Fin sortedList.length, (1 / ((idx.1 : ℝ) + 1)) *
            (M.logUniformLaw hcA hlt).avg (fun i =>
              3 * M.lo i * bit (key sortedList[idx.1] ≤ M.lo i ∧
                M.lo i < max (δ.D v (ι sortedList[idx.1].1)) (δ.D w (ι sortedList[idx.1].1)))) := by
          simp_rw [mul_sum]
          rw [Law.sums]
          apply sum_congr rfl; intro idx _
          rw [← Law.mul]
          congr 1; funext i; ring
      _ ≤ ∑ idx : Fin sortedList.length, (1 / ((idx.1 : ℝ) + 1)) * (3 * b / Real.log J) := by
          apply sum_le_sum; intro idx _
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          let t := sortedList[idx.1]
          let d1 := key t
          let d2 := max (δ.D v (ι t.1)) (δ.D w (ι t.1))
          have hd2_pts : d2 ∈ pts := by
            rcases max_choice (δ.D v (ι t.1)) (δ.D w (ι t.1)) with h | h <;> rw [show d2 = _ from h]
            · exact mem_image.mpr ⟨(v, t.1), mem_product.mpr ⟨hv, t.2⟩, rfl⟩
            · exact mem_image.mpr ⟨(w, t.1), mem_product.mpr ⟨hw, t.2⟩, rfl⟩
          have hdiff : d2 - d1 ≤ b := by
            have h1 := δ.tri v w (ι t.1)
            have h2 := δ.tri w v (ι t.1); rw [δ.symm w v] at h2
            simp only [d1, d2, key]
            rcases le_total (δ.D v (ι t.1)) (δ.D w (ι t.1)) with hle | hle
            · rw [min_eq_left hle, max_eq_right hle]; linarith
            · rw [min_eq_right hle, max_eq_left hle]; linarith
          have hstr := logUniform_straddle_le M hcA hlt (d₁ := d1) (d₂ := d2) min_le_max hd2_pts
          rw [hdiv_eq] at hstr
          exact hstr.trans (div_le_div_of_nonneg_right (by linarith) hlogJ.le)
      _ = (3 * b / Real.log J) * ∑ idx : Fin sortedList.length, (1 : ℝ) / ((idx.1 : ℝ) + 1) := by
          rw [← sum_mul, mul_comm]
      _ ≤ (3 * b / Real.log J) * (1 + Real.log (2 * (N : ℝ))) := by
          have hb0 : 0 ≤ b := δ.pos v w
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          by_cases hlen0 : sortedList.length = 0
          · have hz : ∑ idx : Fin sortedList.length, (1 : ℝ) / ((idx.1 : ℝ) + 1) = 0 :=
              Finset.sum_eq_zero fun idx _ => (Nat.not_lt_zero idx.1 (hlen0 ▸ idx.isLt)).elim
            rw [hz]
            have h2N : (1 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * N)
            linarith [Real.log_nonneg h2N]
          · have hlen1 : 1 ≤ sortedList.length := Nat.pos_of_ne_zero hlen0
            calc ∑ idx : Fin sortedList.length, (1 : ℝ) / ((idx.1 : ℝ) + 1)
                ≤ 1 + Real.log (sortedList.length : ℝ) := harmonic_le_one_add_log _ hlen1
              _ ≤ 1 + Real.log (2 * (N : ℝ)) := by
                  have hle : (sortedList.length : ℝ) ≤ 2 * (N : ℝ) := by
                    rw [hlen]; exact_mod_cast hCand_card
                  linarith [Real.log_le_log (by exact_mod_cast hlen1) hle]


end Round
end Gap
