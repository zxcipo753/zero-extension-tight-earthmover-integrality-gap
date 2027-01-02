module
public import Gap.Chain

@[expose] public section
noncomputable section
namespace Gap
open Finset
open scoped Classical

variable {T U V F Ω Z : Type} [Fintype Ω] [Fintype Z]

inductive Route (r : T → T → Prop) (x : T) : T → ℕ → Prop
  | here : Route r x x 0
  | extend {y z n} : Route r x y n → r y z → Route r x z (n+1)

def unitMetric (d : Distance T) (r : T → T → Prop) :=
  ∀ x y, ∃ n, Route r x y n ∧ d.D x y = n

def selectEnd {m : ℕ} (x y : U) (j : ℕ) (w : Fin m) := if w.val < j then y else x

/-- A coordinate on a subdivided edge, with a common representation for
each adjacent pair. Different edge coordinates may represent a corner. -/
structure Chart (d : Distance T) (e : Distance U) (L : ℝ) (m : ℕ := steps) where
  r : T → T → Prop
  metric : unitMetric d r
  left : T → U
  right : T → U
  pos : T → ℕ
  unit : ∀ x, e.D (left x) (right x) ≤ 1
  segment : ∀ x y, r x y → ∃ u v j, j < m ∧ e.D u v ≤ 1 ∧
    ∀ w : Fin m, (selectEnd (left x) (right x) (pos x) w = selectEnd u v j w ∧
      selectEnd (left y) (right y) (pos y) w = selectEnd u v (j+1) w) ∨
      (selectEnd (left y) (right y) (pos y) w = selectEnd u v j w ∧
      selectEnd (left x) (right x) (pos x) w = selectEnd u v (j+1) w)
  corner : U → T → Prop
  close : ∀ x u, u = left x ∨ u = right x → ∃ t, corner u t ∧ d.D x t ≤ (m:ℝ)
  lift : ∀ u v x y, corner u x → corner v y → d.D x y ≤ (m:ℝ) * e.D u v + 1000 * L

namespace Chart
variable {d : Distance T} {e : Distance U} {L : ℝ} {m : ℕ} (C : Chart d e L m)

def image (w : Fin m) (x : T) := selectEnd (C.left x) (C.right x) (C.pos x) w

theorem eitherEnd (w : Fin m) (x : T) :
    C.image w x = C.left x ∨ C.image w x = C.right x := by
  unfold image selectEnd
  split <;> simp

variable [NeZero m]

theorem adjacent (x y : T) (h : C.r x y) :
    (m:ℝ) * (Law.uniform (Fin m)).avg (fun w => e.D (C.image w x) (C.image w y)) ≤ 1 := by
  obtain ⟨u,v,j,hj,hu,h⟩ := C.segment x y h
  rw [show (m:ℝ) = (Fintype.card (Fin m) : ℝ) by rw [Fintype.card_fin],uniformSum]
  let i : Fin m := ⟨j,hj⟩
  have eq (w : Fin m) : e.D (C.image w x) (C.image w y) =
      if w = i then e.D u v else 0 := by
    have E : e.D (C.image w x) (C.image w y) =
        e.D (selectEnd u v j w) (selectEnd u v (j+1) w) := by
      unfold image
      rcases h w with a|a
      · rw [a.1,a.2]
      · rw [a.1,a.2,e.symm]
    rw [E]
    by_cases hw : w = i
    · subst w; simp [selectEnd,i]
    have ne : w.val ≠ j := fun he => hw (Fin.ext he)
    rw [ite_eq_right hw]
    unfold selectEnd
    split <;> split <;> first | exact e.refl _ | omega
  simpa only [eq,Finset.sum_ite_eq',mem_univ,ite_true] using
    (show (∑ w : Fin m, if w = i then e.D u v else 0) ≤ 1 by simpa using hu)

theorem contraction (x y : T) :
    (m:ℝ) * (Law.uniform (Fin m)).avg (fun w => e.D (C.image w x) (C.image w y)) ≤ d.D x y := by
  obtain ⟨k,h,hk⟩ := C.metric x y
  rw [hk]
  clear hk
  induction h with
  | here => simp [e.refl]
  | @extend u v n _ h ih =>
    have b := (Law.uniform (Fin m)).mono fun w => e.tri (C.image w x) (C.image w u) (C.image w v)
    rw [Law.add] at b
    rw [Nat.cast_succ]
    exact (mul_le_mul_of_nonneg_left b (Nat.cast_nonneg _)).trans
      ((mul_add _ _ _).trans_le (add_le_add ih (C.adjacent _ _ h)))

theorem forward (C : Chart d e L) (w : Fin steps) (x y : T) :
    q * e.D (C.image w x) (C.image w y) ≤ d.D x y + 3*(q-1) := by
  let p := Law.uniform (Fin steps)
  have same (t : Fin steps) (z : T) : e.D (C.image w z) (C.image t z) ≤ 1 := by
    rcases C.eitherEnd w z with h|h <;> rcases C.eitherEnd t z with ht|ht <;>
      rw [h,ht] <;> first | exact C.unit z | rw [e.refl]; norm_num | rw [e.symm]; exact C.unit z
  have le := p.lower (a := e.D (C.image w x) (C.image w y))
    (f := fun t => e.D (C.image t x) (C.image t y) + 2) (fun t => by
      have hy := same t y
      rw [e.symm] at hy
      linarith [same t x,e.tri (C.image w x) (C.image t x) (C.image w y),
        e.tri (C.image t x) (C.image t y) (C.image w y)])
  rw [Law.add,Law.const] at le
  unfold p at le
  have h := C.contraction x y
  rw [stepsQ] at h
  linarith only [mul_le_mul_of_nonneg_left le qPos.le,h,
    show 3 ≤ q by norm_num [q]]

def rounding : Round d e (Fin m) (m:ℝ) (1000*L+2*(m:ℝ)) where
  p := Law.uniform _
  map := C.image
  contraction := C.contraction
  back w x y := by
    obtain ⟨u,hu,hx⟩ := C.close x _ (C.eitherEnd w x)
    obtain ⟨v,hv,hy⟩ := C.close y _ (C.eitherEnd w y)
    rw [d.symm y] at hy
    linarith [C.lift _ _ _ _ hu hv,d.tri x u y,d.tri u v y]

def fixedRound (C : Chart d e L) : Round d e (Fin steps) q (1000*L+2*q) where
  p := Law.uniform _
  map := C.image
  contraction x y := by rw [← stepsQ]; exact C.contraction x y
  back w x y := by rw [← stepsQ]; exact C.rounding.back w x y
end Chart

structure Projection (d : Distance T) (e : Distance U) (L : ℝ) (n : ℕ) where
  Ω : Type
  [fo : Fintype Ω]
  c : ℝ
  R : Round d e Ω (q^n) c
  err : c ≤ (q^n - 1) * (a*L) / 8
  forward : ∀ w x y, q^n * e.D (R.map w x) (R.map w y) ≤ d.D x y + 3*(q^n-1)

attribute [instance] Projection.fo
namespace Projection
variable {d : Distance T} {e : Distance U} {g : Distance V} {L : ℝ} {n : ℕ}
  (P : Projection d e L n)

def initial (d : Distance T) (L : ℝ) : Projection d d L 0 where
  Ω := Unit
  c := 0
  R := ⟨Law.atom (),fun _ x => x,fun _ _ => by simp,fun _ _ _ => by simp⟩
  err := by simp
  forward := by simp

def advance (C : Chart e g L) (hL : q ≤ L) : Projection d g L (n+1) where
  Ω := P.Ω × Fin steps
  c := q^n * (1000*L+2*q) + P.c
  R := { p := pairLaw P.R.p (fun _ => C.fixedRound.p)
         map := fun w x => C.image w.2 (P.R.map w.1 x)
         contraction := fun x y => by
           rw [pow_succ]
           exact (P.R.comp C.fixedRound (pow_pos qPos _).le).contraction x y
         back := fun w x y => by
           rw [pow_succ]
           exact (P.R.comp C.fixedRound (pow_pos qPos _).le).back w x y }
  err := by
    have le : 1000*L+2*q ≤ (q-1)*(a*L)/8 := by unfold q a at *; linarith
    rw [pow_succ]
    linarith only [P.err,mul_le_mul_of_nonneg_left le (pow_pos qPos n).le]
  forward := by
    intro w x y
    simp only [pow_succ]
    linarith only [P.forward w.1 x y,mul_le_mul_of_nonneg_left
      (C.forward w.2 (P.R.map w.1 x) (P.R.map w.1 y)) (pow_pos qPos n).le]

theorem near (w : P.Ω) (x y : T) (h : d.D x y ≤ 32*(q^n * (a*L))) :
    e.D (P.R.map w x) (P.R.map w y) ≤ 32*(a*L)+3 := by
  apply le_of_mul_le_mul_left _ (pow_pos qPos n)
  linarith only [h,P.forward w x y]

def data (hL : 0 < L)
    (sets : ((F ⊕ F) → U) → Partition (F ⊕ F) Z)
    (sd : ∀ f w x y, (sets f).part w x = (sets f).part w y → e.D (f x) (f y) ≤ 1002*L)
    (ss : ∀ f x y, L * (sets f).sep x y ≤ 40960 * e.D (f x) (f y))
    (balls : U → Partition U Z)
    (bd : ∀ t w x y, e.D x t ≤ 32*(a*L)+3 → e.D y t ≤ 32*(a*L)+3 →
      (balls t).part w x = (balls t).part w y → e.D x y ≤ a*L/8)
    (bs : ∀ t x y, e.D x t ≤ 32*(a*L)+3 → e.D y t ≤ 32*(a*L)+3 →
      (a*L) * (balls t).sep x y ≤ 40960 * e.D x y) :
    Stage.LocalData d F (q^n * L) where
  Ω := P.Ω × Z
  sets := P.R.pullSets (pow_pos qPos _) (by
    have h := P.err
    unfold a at h
    linarith only [h,hL,mul_pos (pow_pos qPos n) hL]) sets sd ss
  balls := by
    rw [mul_left_comm]
    exact P.R.pullBalls (pow_pos qPos _) (by linarith only [P.err,mul_pos aPos hL])
      P.near balls bd bs
end Projection
end Gap
