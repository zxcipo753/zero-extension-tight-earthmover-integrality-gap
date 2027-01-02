module
public import Gap.Depth
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section
noncomputable section
namespace Gap
open Finset
open scoped Classical

variable {V Y Ω : Type} [Fintype V] [Fintype Ω]

theorem Partition.compress (P : Partition V Ω) :
    ∃ Q : Partition V (V → V), (∀ x y, Q.sep x y = P.sep x y) ∧
    ∀ w x y, Q.part w x = Q.part w y → x = y ∨ ∃ t, P.part t x = P.part t y := by
  let k := fun w : V → V => if w ∈ Set.range P.part then w else id
  have eq (t) : k (P.part t) = P.part t := ite_eq_left (Set.mem_range_self _)
  refine ⟨⟨P.law.bind (fun t => Law.atom (P.part t)),k⟩,?_,?_⟩
  · intro x y
    simp only [Partition.sep,Law.bind_avg,Law.atom_avg,eq]
  · intro w x y h
    change k w x = k w y at h
    unfold k at h
    split at h
    · rename_i hw
      obtain ⟨t,rfl⟩ := hw
      exact Or.inr ⟨t,h⟩
    · exact Or.inl h

omit [Fintype V] in
theorem Partition.trivialBound (P : Partition V Ω) (x y : V) : P.sep x y ≤ 1 :=
  Law.upper _ (fun _ => (bitRange _).2)

/-- A region is a sparse network with unit edges and short paths for the
pairs in its specified domain. No distribution on forests is supplied. -/
structure Region (D : V → V → ℝ) (L c : ℝ) (pairs : V → V → Prop) where
  Y : Type
  E : Type
  [fy : Fintype Y]
  [fe : Fintype E]
  [ny : Nonempty Y]
  d : Distance Y
  G : Network Y E
  atPoint : V → Y
  back : ∀ x y, D x y ≤ d.D (atPoint x) (atPoint y) + c
  unit : ∀ i, d.D (G.l i) (G.r i) ≤ 1
  sparse : G.sparse univ L
  path : ∀ x y, pairs x y → ∃ k, Route G.adj (atPoint x) (atPoint y) k ∧ (k:ℝ) ≤ D x y

attribute [instance] Region.fy Region.fe Region.ny

theorem Region.partition {D : V → V → ℝ} {L c : ℝ} {pairs : V → V → Prop}
    (R : Region D L c pairs) (hl : 0 < L) (hc : 0 ≤ c) (refl : ∀ x, D x x = 0)
    (m : ℕ) [NeZero m] :
    ∃ P : Partition V (V → V),
      (∀ w x y, P.part w x = P.part w y → D x y ≤ 2*m+c) ∧
      ∀ x y, pairs x y → P.sep x y ≤ (4096/(L+4096)+1/(m:ℝ))*D x y := by
  obtain ⟨p,hp,ps⟩ := R.G.partition R.d hl R.sparse R.unit m
  let q : Partition V (R.G.Woods R.d × Fin m) :=
    ⟨p.law,fun w => name (p.part w ∘ R.atPoint)⟩
  obtain ⟨P,eq,pull⟩ := q.compress
  refine ⟨P,?_,?_⟩
  · intro w x y h
    rcases pull w x y h with rfl|⟨t,ht⟩
    · rw [refl]; positivity
    have he := (sameName (p.part t ∘ R.atPoint) x y).mp ht
    exact (R.back x y).trans (add_le_add_left (hp t _ _ he) _)
  · intro x y h
    obtain ⟨k,path,le⟩ := R.path x y h
    rw [eq]
    have e : q.sep x y = p.sep (R.atPoint x) (R.atPoint y) := by
      simp only [q,Partition.sep,ne_eq,sameName,Function.comp_apply]
    rw [e]
    exact (ps _ _ k path).trans (mul_le_mul_of_nonneg_left le (by positivity))

def nearAt {m : ℕ} (u : V → ℕ) (w : Fin m) (x : V) : Bool := decide (u x ≤ m + w.val)

theorem uniformCount {ι : Type} [Fintype ι] [Nonempty ι] (P : ι → Prop) [DecidablePred P] :
    (Law.uniform ι).avg (fun x => bit (P x)) =
      ((univ.filter P).card : ℝ) / Fintype.card ι := by
  rw [uniformEvent]
  congr 3
  exact congrArg (fun inst : DecidablePred P => @Finset.filter ι P inst univ) (Subsingleton.elim _ _)

omit [Fintype V] in
theorem threshold {m : ℕ} [NeZero m] (u : V → ℕ) (x y : V) {b : ℝ}
    (a : (u x : ℝ) ≤ u y + b) (a' : (u y : ℝ) ≤ u x + b) :
    (Law.uniform (Fin m)).avg (fun w => bit (nearAt u w x ≠ nearAt u w y)) ≤ b/m := by
  rw [uniformCount,Fintype.card_fin]
  apply div_le_div_of_nonneg_right _ (by positivity)
  let Q := fun w : Fin m => nearAt u w x ≠ nearAt u w y
  have bound : (univ.filter Q).card ≤
      (Ico (min (u x) (u y)) (max (u x) (u y))).card := by
    apply card_le_card_of_injOn (fun w => m+w.val)
    · intro w hw
      have h := (mem_filter.mp hw).2
      apply mem_Ico.mpr
      simp only [min_le_iff,lt_max_iff]
      unfold Q nearAt at h
      by_cases l : u x ≤ m+w.val <;> by_cases r : u y ≤ m+w.val <;>
        simp [l,r] at h <;> omega
    · intro w _ v _ he
      exact Fin.ext (Nat.add_left_cancel he)
  rw [Nat.card_Ico] at bound
  refine (Nat.cast_le (α := ℝ) |>.mpr bound).trans ?_
  rw [Nat.cast_sub (min_le_max),Nat.cast_max,Nat.cast_min]
  rcases le_total (u x:ℝ) (u y:ℝ) with h|h
  · rw [max_eq_right h,min_eq_left h];linarith
  · rw [max_eq_left h,min_eq_right h];linarith
end Gap
