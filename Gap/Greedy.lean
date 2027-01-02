module
public import Gap.Woods

@[expose] public section
noncomputable section
namespace Gap
open Finset
open scoped Classical
namespace Network

variable {V E : Type} (G : Network V E) (d : Distance V)

def sparse (s : Finset E) (L : ℝ) := ∀ U : Finset V,
  L * (G.inside s U).card ≤ (L + 4096) * ((U.card - 1 : ℕ) : ℝ)

theorem divide (s : Finset E) (U W : Finset V) (hw : W ⊆ U) (cl : G.closed s W) :
    (G.inside s U).card = (G.inside s W).card + (G.inside s (U \ W)).card := by
  have hd : Disjoint (G.inside s W) (G.inside s (U \ W)) := by
    apply disjoint_left.mpr
    intro e h h'
    exact (mem_sdiff.mp (mem_filter.mp h').2.1).2 (mem_filter.mp h).2.1
  rw [← card_union_of_disjoint hd]
  congr 1
  ext e
  simp only [inside,mem_union,mem_filter,mem_sdiff]
  by_cases he : e ∈ s
  · have a := cl e he
    have b : G.l e ∈ W → G.l e ∈ U := fun h => hw h
    have c : G.r e ∈ W → G.r e ∈ U := fun h => hw h
    tauto
  · simp [he]

variable [Fintype V] {L : ℝ}

theorem rank (s t : Finset E) (hl : 0 < L) (sp : G.sparse s L) (hs : G.spans s t) :
    L * s.card ≤ (L + 4096) * t.card := by
  have bound (U : Finset V) (cl : G.closed t U) :
      L * (G.inside s U).card ≤ (L + 4096) * (G.inside t U).card := by
    induction he : U.card using Nat.strong_induction_on generalizing U with
    | h n ih =>
      by_cases em : U = ∅
      · simp [em,inside]
      by_cases split : ∃ W, W ⊆ U ∧ W.Nonempty ∧ W ≠ U ∧ G.closed t W
      · obtain ⟨W,sub,ne,neq,cw⟩ := split
        have cs : G.closed t (U \ W) := by
          intro i hi
          simp only [mem_sdiff,cl i hi,cw i hi]
        have ls := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub,neq⟩)
        have lr : (U \ W).card < n := by
          rw [card_sdiff_of_subset sub]; have := card_pos.mpr ne; omega
        rw [G.divide s U W sub (hs W cw),G.divide t U W sub cw,Nat.cast_add,Nat.cast_add,
          mul_add,mul_add]
        exact add_le_add (ih _ (ls.trans_eq he) _ cw rfl) (ih _ lr _ cs rfl)
      have a : U.card ≤ (G.inside t U).card + 1 := by
        apply G.connectedCount t U (nonempty_iff_ne_empty.mpr em)
        intro W sub ne neq
        by_contra! hn
        apply split
        refine ⟨W,sub,ne,neq,?_⟩
        intro i hi
        by_cases il : G.l i ∈ U
        · exact hn i (mem_filter.mpr ⟨hi,il,(cl i hi).mp il⟩)
        · exact iff_of_false (fun h => il (sub h)) (fun h => il ((cl i hi).mpr (sub h)))
      exact (sp U).trans (mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (by omega)) (by positivity))
  simpa [inside] using bound univ (fun _ _ => by simp)

theorem greedy (hl : 0 < L) (s : Finset E) (sp : G.sparse s L)
    (unit : ∀ i ∈ s, d.D (G.l i) (G.r i) ≤ 1)
    (g : E → ℝ) (pos : ∀ i ∈ s, 0 ≤ g i) :
    ∃ t, t ⊆ s ∧ G.forest d t ∧ L * ∑ i ∈ s, g i ≤ (L+4096) * ∑ i ∈ t, g i := by
  induction he : s.card using Nat.strong_induction_on generalizing s g with
  | h n ih =>
    rcases s.eq_empty_or_nonempty with rfl|ne
    · exact ⟨∅,Subset.rfl,G.empty d,by simp⟩
    obtain ⟨i,hi,least⟩ := exists_min_image s g ne
    let r := fun j => g j - g i
    have hp (j) (h : j ∈ s) : 0 ≤ r j := sub_nonneg.mpr (least j h)
    have small : (s.erase i).card < n := (card_erase_lt_of_mem hi).trans_eq he
    have sub := erase_subset i s
    have sparse' : G.sparse (s.erase i) L := by
      intro U
      have h : G.inside (s.erase i) U ⊆ G.inside s U := filter_subset_filter _ sub
      exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card h)) hl.le).trans (sp U)
    obtain ⟨b,hb,fb,good⟩ := ih _ small _ sparse' (fun j h => unit j (sub h))
      r (fun j h => hp j (sub h)) rfl
    obtain ⟨t,bt,ts,ft,span⟩ := G.extend d s b (hb.trans sub) fb unit
    refine ⟨t,ts,ft,?_⟩
    have add := sum_le_sum_of_subset_of_nonneg (f := r) bt (fun j h _ => hp j (ts h))
    have h1 : ∑ j ∈ s.erase i, r j = ∑ j ∈ s, r j := by
      simpa [r] using sum_erase_add _ r hi
    rw [h1] at good
    have h2 := good.trans (mul_le_mul_of_nonneg_left add (by positivity))
    simp only [r,sum_sub_distrib,sum_const,nsmul_eq_mul] at h2
    linarith only [h2,mul_le_mul_of_nonneg_right (G.rank s t hl sp span) (pos i hi)]

variable [Fintype E]
def Woods := {s : Finset E // G.forest d s}

instance : Fintype (G.Woods d) := by unfold Woods;infer_instance

theorem sample (hl : 0 < L) (sp : G.sparse univ L)
    (unit : ∀ i, d.D (G.l i) (G.r i) ≤ 1) :
    ∃ p : Law (G.Woods d), ∀ i, p.avg (fun w => bit (i ∉ w.val)) ≤ 4096 / (L+4096) := by
  apply mixture (fun w : G.Woods d => fun i : E => bit (i ∉ w.val))
  intro g h
  obtain ⟨t,_,ft,good⟩ := G.greedy d hl univ sp (fun i _ => unit i) g (fun i _ => h i)
  refine ⟨⟨t,ft⟩,?_⟩
  have eq (i : E) : g i * (bit (i ∉ t) - 4096/(L+4096)) =
      (g i - if i ∈ t then g i else 0) - g i * (4096/(L+4096)) := by
    by_cases hi : i ∈ t <;> simp [bit,hi] ; ring
  simp only [eq,sum_sub_distrib,← sum_mul,← sum_filter]
  rw [filter_mem_eq_inter,univ_inter]
  field_simp
  linarith
end Network
end Gap
