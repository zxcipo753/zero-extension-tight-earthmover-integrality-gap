module
public import Gap.CutLoad
public import Gap.DescentGraph

@[expose] public section
noncomputable section
namespace Gap
open Finset
open scoped Classical
namespace Base
variable {V E F : Type} [Fintype E] [Fintype F] [Nonempty F] (B : Base V E) (l : ℕ)

theorem cutTotal (ok : B.Admissible) (hl : 10000 ≤ l) (size : Fintype.card F = 2^l)
    (v : V × F) (Q : Finset (B.Index l F))
    (h : ∀ i ∈ Q, v ∈ B.touch l i ∧ ¬ B.dense l (B.event l i)) :
    ∑ i ∈ Q, (B.event l i).weight ≤ 1/8000 := by
  let L := univ.filter (fun e => B.src e = v.1 ∨ B.dst e = v.1)
  have le : ∑ _ ∈ L, 2/(Fintype.card F:ℝ) ≤ 1/8000 := by
    have a : (L.card:ℝ) ≤ 200 := by exact_mod_cast ok.degree v.1
    have b : (3200000:ℝ) ≤ Fintype.card F := by
      have c : 3200000 ≤ Fintype.card F := by
        rw [size]
        exact (show 3200000 ≤ 2^22 by norm_num).trans (Nat.pow_le_pow_right (by decide) (by omega))
      exact_mod_cast c
    rw [sum_const,nsmul_eq_mul,← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith
  apply le_trans _ le
  apply sumCover _ _ (B.weightPos l) L
    (fun e i => ∃ D, B.designated D ∧ e ∈ D ∧ badCut D (B.event l i))
  · intro i hi
    have bad : B.danger l (B.event l i).target (B.event l i).rows := (B.witness l i).choose_spec.1.1
    obtain ⟨D,X,Y,hd,hxy,sub,big⟩ := bad.resolve_left (h i hi).2
    have meet : ∃ e ∈ L, e ∈ D := by
      rcases mem_union.mp (h i hi).1 with h'|h'
      · obtain ⟨e,he,eq⟩ := mem_image.mp h'
        exact ⟨e.1,mem_filter.mpr ⟨mem_univ _,Or.inl (Prod.mk.inj eq).1⟩,(mem_filter.mp (sub he)).2.1⟩
      · obtain ⟨e,he,eq⟩ := mem_image.mp h'
        exact ⟨e.1,mem_filter.mpr ⟨mem_univ _,Or.inr (Prod.mk.inj eq).1⟩,(mem_filter.mp (sub he)).2.1⟩
    obtain ⟨e,he,ed⟩ := meet
    exact ⟨e,he,D,hd,ed,X,Y,hxy,sub,big⟩
  · intro e _
    by_cases has : ∃ D, B.designated D ∧ e ∈ D
    · obtain ⟨D,hd,he⟩ := has
      apply B.fixedBundle l D (B.size D hd)
      intro i hi
      obtain ⟨U,hu,hv,hb⟩ := (selected hi).2
      rwa [ok.separate U D hu hd e hv he] at hb
    · rw [sum_eq_zero (fun i hi => by
        obtain ⟨D,hd,he,_⟩ := (selected hi).2
        exact (has ⟨D,hd,he⟩).elim)]
      positivity

omit [Nonempty F] in
theorem splitLight {I K : Type} [Fintype I] (A : I → ListEvent E F)
    (points : I → Finset K) (p : I → Prop)
    (a : ∀ v Q, (∀ i ∈ Q, v ∈ points i ∧ p i) → ∑ i ∈ Q, (A i).weight ≤ 1/8000)
    (b : ∀ v Q, (∀ i ∈ Q, v ∈ points i ∧ ¬ p i) → ∑ i ∈ Q, (A i).weight ≤ 1/8000) :
    light A points := by
  intro v
  let Q := univ.filter (fun i => v ∈ points i)
  rw [← sum_filter_add_sum_filter_not Q p]
  exact (add_le_add (a v _ fun _ hi =>
    ⟨(mem_filter.mp (mem_filter.mp hi).1).2,(mem_filter.mp hi).2⟩)
    (b v _ fun _ hi =>
    ⟨(mem_filter.mp (mem_filter.mp hi).1).2,(mem_filter.mp hi).2⟩)).trans (by norm_num)

theorem load (ok : B.Admissible) (hl : 10000 ≤ l) (size : Fintype.card F = 2^l) :
    light (B.event l (F := F)) (B.touch l) := by
  exact splitLight _ _ (fun i => B.dense l (B.event l i)) (B.sparseTotal l ok hl size)
    (B.cutTotal l ok hl size)

theorem uniformLift (ok : B.Admissible) (hl : 10000 ≤ l) (size : Fintype.card F = 2^l) :
    ∃ w : Lift E F, B.Simple w ∧
      (∀ U : Finset (V × F), 2 ≤ U.card → cap U →
        l*(B.induced w U).card ≤ (l+4096)*(U.card-1)) ∧
      ∀ D, ∀ X Y : Finset F, B.designated D → X.card + Y.card ≤ Fintype.card F →
        X.card + Y.card ≤ cutSize w D X Y := by
  obtain ⟨w,sp,cut⟩ := B.lift l (B.load l ok hl size)
  exact ⟨w,B.twoPoint ok (by omega) size w sp,sp,cut⟩
end Base

theorem allLoads (l : ℕ) (hl : 10000 ≤ l) : UniformLoad (Fin (2^l)) l :=
  fun B h => B.load l h hl (Fintype.card_fin _)

theorem geometryExists (l : ℕ) (hl : 1310720000000 ≤ l) : Nonempty (Geometry l) := by
  have b : 1 < 2^l := one_lt_pow₀ (by decide) (by omega)
  have : Nontrivial (Fin (2^l)) := Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_fin];exact b)
  exact Network.realize hl (Fintype.card_fin _) (allLoads l (by omega))

theorem gap :
    ∃ c : ℝ, 0 < c ∧ ∃ k₀ : ℕ, ∀ k ≥ k₀,
      (∃ A : Example, Fintype.card A.T = k ∧ A.ratios (c * rateTwo k)) ∧
      (∃ A : Example, A.excludes k ∧ A.ratios (c * rateTwo k)) :=
  geometricComparison 1310720000000 geometryExists
end Gap
