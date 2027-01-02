module
public import Gap.Greedy
public import Gap.Projection
public import Mathlib.Data.Nat.ModEq

@[expose] public section
noncomputable section
namespace Gap
open Finset
open scoped Classical

variable {V E Ω : Type} [Fintype Ω]

theorem Partition.along (P : Partition V Ω) {r : V → V → Prop} {b : ℝ}
    (step : ∀ x y, r x y → P.sep x y ≤ b) {x y : V} {k : ℕ}
    (path : Route r x y k) : P.sep x y ≤ b*k := by
  induction path with
  | here => simp [Partition.sep,bit]
  | @extend u v n _ h ih =>
    have a : P.sep x v ≤ P.sep x u + P.sep u v := by
      unfold Partition.sep
      rw [← Law.add]
      apply Law.mono
      intro w
      by_cases eq : P.part w x = P.part w u
      · rw [eq,show bit (P.part w u ≠ P.part w u) = 0 by simp [bit],zero_add]
      by_cases eq' : P.part w x = P.part w v
      · exact (show bit (P.part w x ≠ P.part w v) = 0 by simp [bit,eq']).trans_le
          (add_nonneg (bitRange _).1 (bitRange _).1)
      · simp only [bit,ite_eq_left eq,ite_eq_left eq']
        split <;> norm_num
    rw [Nat.cast_succ,mul_add,mul_one]
    exact a.trans (add_le_add ih (step _ _ h))

namespace Network

variable (d : Distance V) {m : ℕ} [NeZero m]

def ancestor (p : V → V) (x : V) : ℕ → V
  | 0 => x
  | j+1 => ancestor p (p x) j

theorem travel (p : V → V) (h : ∀ x, d.D x (p x) ≤ 1) (x : V) (j : ℕ) :
    d.D x (ancestor p x j) ≤ j := by
  induction j generalizing x with
  | zero => simp [ancestor,d.refl]
  | succ j ih =>
    rw [ancestor,Nat.cast_succ,add_comm]
    exact (d.tri _ (p x) _).trans (add_le_add (h x) (ih _))

def mark (n : V → ℕ) (p : V → V) (w : Fin m) (x : V) :=
  ancestor p x ((n x + w.val) % m)

theorem cut (n : V → ℕ) (p : V → V) (x y : V) (h : oriented n p x y) :
    (Law.uniform (Fin m)).avg (fun w => bit (mark n p w x ≠ mark n p w y)) ≤ 1/(m:ℝ) := by
  have hm : 0 < m := NeZero.pos _
  have split (w : Fin m) (hne : mark n p w x ≠ mark n p w y) :
      (n x + w.val) % m = m-1 := by
    by_contra h'
    have hl := Nat.mod_lt (n x + w.val) hm
    have eq : (n y + w.val) % m = (n x + w.val) % m + 1 := by
      rw [h.1,add_right_comm,← Nat.mod_add_mod, Nat.mod_eq_of_lt (by omega)]
    apply hne
    rw [mark,mark,eq,ancestor,h.2]
  rw [uniformEvent,Fintype.card_fin]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hcard : (univ.filter fun w : Fin m => mark n p w x ≠ mark n p w y).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    have eq : n x + i.val ≡ n x + j.val [MOD m] :=
      (split i (mem_filter.mp hi).2).trans (split j (mem_filter.mp hj).2).symm
    exact Fin.ext ((Nat.ModEq.add_left_cancel' _ eq).eq_of_lt_of_lt i.isLt j.isLt)
  exact_mod_cast hcard

variable (G : Network V E) [Fintype V] [Fintype E]

def adj (x y : V) := ∃ i, (G.l i = x ∧ G.r i = y) ∨ (G.l i = y ∧ G.r i = x)

theorem partition [Nonempty V] {L : ℝ} (hl : 0 < L) (sp : G.sparse univ L)
    (unit : ∀ i, d.D (G.l i) (G.r i) ≤ 1) (m : ℕ) [NeZero m] :
    ∃ P : Partition V (G.Woods d × Fin m),
      (∀ w x y, P.part w x = P.part w y → d.D x y ≤ 2*m) ∧
      ∀ x y k, Route G.adj x y k → P.sep x y ≤ (4096/(L+4096) + 1/(m:ℝ))*k := by
  obtain ⟨p,hp⟩ := G.sample d hl sp unit
  obtain ⟨z⟩ := ‹Nonempty V›
  choose n parent h using fun t : G.Woods d => t.property z
  let P : Partition V (G.Woods d × Fin m) :=
    ⟨pairLaw p (fun _ => Law.uniform _),fun w => mark (n w.1) (parent w.1) w.2⟩
  refine ⟨P,?_,?_⟩
  · intro w x y eq
    have a (u) : d.D u (P.part w u) ≤ (m : ℝ) :=
      (travel d _ (h w.1).2.1 _ _).trans (Nat.cast_le.mpr (Nat.mod_lt _ (NeZero.pos _)).le)
    have ax := a x
    rw [eq] at ax
    rw [two_mul]
    exact (d.tri x (P.part w y) y).trans (add_le_add ax ((d.symm _ _).trans_le (a y)))
  · have edge (i : E) : P.sep (G.l i) (G.r i) ≤ 4096/(L+4096) + 1/(m:ℝ) := by
      unfold Partition.sep P
      rw [pairAvg]
      apply le_trans _ (add_le_add (hp i) (le_refl _))
      rw [← p.const (1/(m:ℝ)),← Law.add]
      apply p.mono
      intro t
      by_cases hi : i ∈ t.val
      · rw [show bit (i ∉ t.val) = 0 by simp [bit,hi],zero_add]
        rcases (h t).2.2 i hi with e|e
        · exact cut _ _ _ _ e
        · simpa only [ne_comm] using (cut (m := m) _ _ _ _ e)
      · rw [show bit (i ∉ t.val) = 1 by simp [bit,hi]]
        exact Law.upper _ fun _ => (bitRange _).2.trans (le_add_of_nonneg_right (by positivity))
    intro x y k path
    refine P.along ?_ path
    rintro u v ⟨i,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · exact edge i
    · simpa only [Partition.sep,ne_comm] using edge i
end Network
end Gap
