module
public import Gap.Entropy
@[expose] public section
noncomputable section
namespace Gap
open Finset Real
open scoped Classical
namespace Base
variable {V E F : Type} [Fintype E] [Fintype F] (B : Base V E) (l : ℕ)

theorem selected {I : Type} {s : Finset I} {P : I → Prop} {i : I}
    (h : i ∈ @Finset.filter _ P (fun _ => Classical.propDecidable _) s) : i ∈ s ∧ P i :=
  (@mem_filter _ P (fun _ => Classical.propDecidable _) _ _).mp h

def crowded (D : Finset E) (X Y : Finset F) (A : ListEvent E F) :=
  X.card + Y.card ≤ Fintype.card F ∧ A.rows ⊆ inner A.target D X Y ∧
    99*(X.card+Y.card) < 2*A.rows.card

theorem bounds (D : Finset E) (hd : D.card = 100) (X Y : Finset F)
    (A : ListEvent E F) (h : crowded D X Y A) :
    A.rows ⊆ D ×ˢ X ∧ 0 < X.card ∧ 10*Y.card ≤ 11*X.card ∧
    5*X.card ≤ 3*Fintype.card F ∧ 98*X.card ≤ A.rows.card ∧ A.rows.card ≤ 100*X.card := by
  obtain ⟨hxy,sub,large⟩ := h
  have a : A.rows ⊆ D ×ˢ X := by
    intro i hi
    obtain ⟨a,b,_⟩ := (mem_filter.mp (sub hi)).2
    exact mem_product.mpr ⟨a,b⟩
  have b : A.rows.card ≤ (D ×ˢ Y).card := by
    apply card_le_card_of_injOn (fun i => (i.1,A.target i.1 i.2))
    · intro i hi
      obtain ⟨a,_,b⟩ := (mem_filter.mp (sub hi)).2
      exact mem_product.mpr ⟨a,b⟩
    · rintro ⟨e,x⟩ _ ⟨f,y⟩ _ h
      obtain ⟨rfl,h⟩ := Prod.mk.inj (show (e,A.target e x) = (f,A.target f y) from h)
      rw [(A.target e).injective h]
  have c := card_le_card a
  rw [card_product,hd] at b c
  exact ⟨a,by omega,by omega,by omega,by omega,by omega⟩

theorem compatibleUnique (i j : B.Index l F) (w : Lift E F)
    (same : (B.event l i).rows = (B.event l j).rows)
    (a : (B.event l i).holds w) (b : (B.event l j).holds w) : i = j := by
  have eq (k : B.Index l F) (h : (B.event l k).holds w) :
      k.val = pattern (B.event l k).rows w := by
    have e : pattern (B.event l k).rows (B.event l k).target = k.val :=
      (B.witness l k).choose_spec.2
    rw [← e]
    exact image_congr fun r hr => Prod.ext rfl (h r hr).symm
  apply Subtype.ext
  rw [eq i a,eq j b,same]

theorem weightPos (i : B.Index l F) : 0 ≤ (B.event l i).weight := by
  unfold ListEvent.weight ListEvent.prob; positivity

variable [Nonempty F]
theorem fixedRows (s : Finset (E × F)) (Y : Finset F) (a : ℕ)
    (Q : Finset (B.Index l F))
    (h : ∀ i ∈ Q, (B.event l i).rows = s ∧ 98*a ≤ s.card ∧ s.card ≤ 100*a ∧
      ∀ r ∈ s, (B.event l i).target r.1 r.2 ∈ Y) :
    ∑ i ∈ Q, (B.event l i).weight ≤ ((Y.card:ℝ)/Fintype.card F)^(98*a) * 4^a := by
  rcases eq_empty_or_nonempty Q with rfl|⟨i,hi⟩
  · rw [sum_empty]; positivity
  obtain ⟨_,low,high,_⟩ := h i hi
  let Z := fun i => (univ : Finset (Lift E F)).filter (B.event l i).holds
  have dis : Set.PairwiseDisjoint ↑Q Z := by
    intro i hi j hj hn
    apply disjoint_left.mpr
    intro w a b
    exact hn (B.compatibleUnique l i j w ((h _ hi).1.trans (h _ hj).1.symm)
      (mem_filter.mp a).2 (mem_filter.mp b).2)
  have sub : Q.biUnion Z ⊆ ListEvent.hits s Y := by
    intro w hw
    obtain ⟨i,hi,hw⟩ := mem_biUnion.mp hw
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    intro r hr
    rw [(mem_filter.mp hw).2 r (by rw [(h _ hi).1];exact hr)]
    exact (h _ hi).2.2.2 r hr
  have prob : ∑ i ∈ Q, (B.event l i).prob ≤ ((Y.card:ℝ)/Fintype.card F)^(98*a) := by
    apply le_trans _ (pow_le_pow_of_le_one (by positivity)
      (show (Y.card:ℝ)/Fintype.card F ≤ 1 from (div_le_one (by positivity)).mpr
        (by exact_mod_cast card_le_univ Y)) low)
    apply le_trans _ (ListEvent.hitProbability s Y)
    unfold ListEvent.prob
    rw [← sum_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hh := card_le_card sub
    rw [card_biUnion dis] at hh
    exact_mod_cast hh
  apply le_trans _ (mul_le_mul_of_nonneg_right prob (by positivity : (0:ℝ) ≤ 4^a))
  rw [sum_mul]
  apply sum_le_sum
  intro j hj
  unfold ListEvent.weight
  apply mul_le_mul_of_nonneg_left _ (by unfold ListEvent.prob; positivity)
  apply le_trans _ (expFour a)
  rw [(h _ hj).1,exp_le_exp]
  linarith [show (s.card:ℝ) ≤ 100*a by exact_mod_cast high]

theorem fixedSides (D : Finset E) (hd : D.card = 100) (X Y : Finset F)
    (Q : Finset (B.Index l F)) (h : ∀ i ∈ Q, crowded D X Y (B.event l i)) :
    ∑ i ∈ Q, (B.event l i).weight ≤
      ((X.card:ℝ)/Fintype.card F)^X.card * ((X.card:ℝ)/Fintype.card F)^Y.card *
        (1/((Fintype.card F:ℝ)^2 * (4^X.card * 4^X.card))) := by
  rcases eq_empty_or_nonempty Q with rfl|⟨i,hi⟩
  · rw [sum_empty];positivity
  obtain ⟨_,ha,hb,half,_⟩ := bounds D hd X Y _ (h i hi)
  apply le_trans _ (chargeSides ha Fintype.card_pos hb half)
  let W := D ×ˢ X
  let Z := W.powerset.filter fun t => t.card ≤ 2*X.card
  let cost := ((Y.card:ℝ)/Fintype.card F)^(98*X.card) * 4^X.card
  have le : ∑ _ ∈ Z, cost ≤ (2^16:ℝ)^X.card * cost := by
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (countNear W _ (by rw [show W = D ×ˢ X by rfl,card_product,hd]))
      (by unfold cost;positivity)
  apply le_trans _ le
  apply sumCover _ _ (B.weightPos l) Z (fun t i => (B.event l i).rows = W \ t)
  · intro j hj
    obtain ⟨sub,_,_,_,lo,_⟩ := bounds D hd X Y _ (h j hj)
    refine ⟨W \ (B.event l j).rows,mem_filter.mpr ⟨mem_powerset.mpr sdiff_subset,?_⟩,
      ?_⟩
    · rw [card_sdiff_of_subset sub,card_product,hd]
      omega
    · ext x; simp only [mem_sdiff]
      have hh : x ∈ (B.event l j).rows → x ∈ W := fun hx => sub hx
      tauto
  · intro t _
    apply B.fixedRows l (W \ t) Y X.card
    intro j hj
    obtain ⟨hj,eq⟩ := selected hj
    have c := h j hj
    obtain ⟨_,_,_,_,lo,hi⟩ := bounds D hd X Y _ c
    rw [← eq]
    exact ⟨rfl,lo,hi,fun r hr => (mem_filter.mp (c.2.1 hr)).2.2.2⟩

def badCut (D : Finset E) (A : ListEvent E F) := ∃ X Y, crowded D X Y A

theorem fixedBundle (D : Finset E) (hd : D.card = 100)
    (Q : Finset (B.Index l F)) (h : ∀ i ∈ Q, badCut D (B.event l i)) :
    ∑ i ∈ Q, (B.event l i).weight ≤ 2/(Fintype.card F:ℝ) := by
  let n := Fintype.card F
  have bound : ∑ _ ∈ range (n+1), 1/(n:ℝ)^2 ≤ 2/(n:ℝ) := by
    have hp : 0 < n := Fintype.card_pos
    rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    field_simp
    linarith [show (1:ℝ) ≤ n by exact_mod_cast hp]
  apply le_trans _ bound
  apply sumCover _ _ (B.weightPos l) _ (fun a i => ∃ X Y, X.card = a ∧ crowded D X Y (B.event l i))
  · intro i hi
    obtain ⟨X,Y,c⟩ := h i hi
    exact ⟨X.card,mem_range.mpr (Nat.lt_succ_of_le (card_le_univ X)),X,Y,rfl,c⟩
  intro a _
  apply le_trans _ (sidesSum (I := F) a)
  apply sumCover _ _ (B.weightPos l) _ (fun Z i => Z.1.card = a ∧ crowded D Z.1 Z.2 (B.event l i))
  · intro i hi
    obtain ⟨X,Y,hx,c⟩ := (selected hi).2
    exact ⟨(X,Y),by simp,hx,c⟩
  rintro ⟨X,Y⟩ _
  by_cases eq : X.card = a
  · subst a
    exact B.fixedSides l D hd X Y _ (fun _ hi => (selected hi).2.2)
  · have emp : ∀ i : B.Index l F, ¬ ((X,Y).1.card = a ∧ crowded D X Y (B.event l i)) := by
      intro i h; exact eq h.1
    rw [sum_eq_zero (fun i hi => (emp i (selected hi).2).elim)]
    positivity
end Base
end Gap
