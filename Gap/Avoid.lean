module
public import Gap.Switch

@[expose] public section
noncomputable section
namespace Gap
open Finset
open scoped Classical


variable {B F I : Type} [Fintype B] [Fintype F]

theorem uniformEvent {U : Type} [Fintype U] [Nonempty U] (P : U → Prop) :
    (Law.uniform U).avg (fun x => bit (P x)) =
      ((univ.filter P).card : ℝ) / Fintype.card U := by
  simp only [Law.avg,Law.uniform,bit,mul_ite,mul_one,mul_zero,← sum_filter,
    sum_const,nsmul_eq_mul]
  ring

namespace ListEvent
variable (A : I → ListEvent B F)

def prob (C : ListEvent B F) :=
  ((univ.filter C.holds).card : ℝ) / Fintype.card (Lift B F)

theorem lopsided (i : I) (s : Finset I)
    (hn : ∀ j ∈ s, ¬ (A i).conflict (A j)) :
    avoid (Law.uniform (Lift B F)) (fun j => (A j).holds) s -
      avoid (Law.uniform (Lift B F)) (fun j => (A j).holds) (insert i s) ≤
      (A i).prob * avoid (Law.uniform (Lift B F)) (fun j => (A j).holds) s := by
  let P := fun w => ∀ j ∈ s, ¬ (A j).holds w
  have stable (w : Lift B F) (b : B) (x y : F) (hr : (b,x) ∈ (A i).rows)
      (hx : w b x = (A i).target b x) (hp : P w) : P (switch w b x y) :=
    fun j hj hc => hp j hj ((A i).preserve (hn j hj) hr hx hc)
  have h := (A i).count P stable (A i).rows (by exact fun _ h => h)
  have eq (Q : Lift B F → Prop) : (A i).compatible (A i).rows Q =
      univ.filter (fun w => (A i).holds w ∧ Q w) := by
    ext; simp [member,holds]
  have et : (A i).compatible (A i).rows (fun _ => True) = univ.filter (A i).holds := by
    ext; simp [member,holds]
  rw [et,eq] at h
  have sub (w : Lift B F) :
      bit (∀ j ∈ s, ¬ (A j).holds w) - bit (∀ j ∈ insert i s, ¬ (A j).holds w) =
      bit ((A i).holds w ∧ P w) := by
    simp only [forall_mem_insert]
    change bit (P w) - bit (¬ (A i).holds w ∧ P w) = _
    by_cases ha : (A i).holds w <;> by_cases hp : P w <;> simp [bit,ha,hp]
  unfold avoid prob
  rw [← Law.sub]
  simp only [sub,uniformEvent]
  rw [div_mul_div_comm,div_le_div_iff₀ (by positivity) (by positivity)]
  rw [← mul_assoc]
  norm_cast
  apply Nat.mul_le_mul_right
  convert h using 1
  congr 2
  ext
  simp [P]

variable [Fintype I]
def weight (C : ListEvent B F) := C.prob * Real.exp (C.rows.card / 1000 : ℝ)

theorem avoidLists {K : Type} (touch : I → Finset K)
    (nonempty : ∀ i, (touch i).Nonempty)
    (size : ∀ i, (touch i).card ≤ 2 * (A i).rows.card)
    (meet : ∀ i j, (A i).conflict (A j) → ¬Disjoint (touch i) (touch j))
    (load : ∀ k, ∑ i ∈ univ.filter (fun i => k ∈ touch i), (A i).weight ≤ 1/4000) :
    ∃ w, ∀ i, ¬ (A i).holds w := by
  let N := fun i => univ.filter fun j => (A i).conflict (A j)
  have hp (i) : 0 ≤ (A i).weight := by unfold weight prob; positivity
  have one (i k) (hk : k ∈ touch i) :
      (A i).weight ≤ ∑ j ∈ univ.filter (fun j => k ∈ touch j), (A j).weight :=
    single_le_sum (fun j _ => hp j) (mem_filter.mpr ⟨mem_univ _,hk⟩)
  apply localLemma (Law.uniform (Lift B F)) (fun i => (A i).holds) N
    (fun i => (A i).prob) (fun i => (A i).rows.card)
  · intro i s _ hd
    exact lopsided A i s fun j hj hc =>
      disjoint_left.mp hd hj (mem_filter.mpr ⟨mem_univ _,hc⟩)
  · intro i
    obtain ⟨k,hk⟩ := nonempty i
    exact ⟨hp i,(one i k hk).trans ((load k).trans (by norm_num))⟩
  · intro i
    let g := fun k j => if k ∈ touch j then (A j).weight else 0
    have h1 : ∑ j ∈ N i, (A j).weight ≤ ∑ j ∈ N i, ∑ k ∈ touch i, g k j := by
      apply sum_le_sum
      intro j hj
      obtain ⟨k,hi,hj'⟩ := not_disjoint_iff.mp (meet i j (mem_filter.mp hj).2)
      have hh := single_le_sum (f := fun k => g k j) (s := touch i)
        (fun k _ => by unfold g;split;exact hp j;exact le_rfl) hi
      simpa [g,hj'] using hh
    rw [sum_comm (s := N i) (t := touch i)] at h1
    have h2 (k : K) : ∑ j ∈ N i, g k j ≤ 1/4000 := by
      have hh := sum_le_sum_of_subset_of_nonneg (f := g k) (subset_univ (N i))
        (fun j _ _ => by unfold g;split;exact hp j;exact le_rfl)
      unfold g at hh
      rw [← sum_filter (s := univ)] at hh
      exact hh.trans (load k)
    have h3 := sum_le_sum (s := touch i) (fun k _ => h2 k)
    rw [sum_const,nsmul_eq_mul] at h3
    have h4 : ((touch i).card : ℝ) ≤ 2 * (A i).rows.card := by exact_mod_cast size i
    change 2 * ∑ j ∈ N i, (A j).weight ≤ _
    linarith
end ListEvent
end Gap
