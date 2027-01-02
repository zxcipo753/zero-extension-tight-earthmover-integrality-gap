module
public import Gap.Construction

@[expose] public section
noncomputable section
namespace Gap
open Finset
open scoped Classical

variable {X T F Y : Type} [Fintype X] [Fintype T] [Fintype F] [Nonempty F] [Fintype Y]
  {O : Origin X T F} {l n : ℕ} {A : Stage X Y} {e : Distance Y}

omit [Fintype T] [Fintype Y] in
theorem Chart.spacing {d : Distance T} {L : ℝ} (c : Chart d e L)
    (strict : ∀ x y, x ≠ y → 0 < d.D x y) : Spaced d := by
  intro x y ne
  obtain ⟨k,_,hk⟩ := c.metric x y
  have h := strict x y ne
  rw [hk] at h ⊢
  exact Nat.one_le_cast.mpr (Nat.cast_pos.mp h)

theorem Construction.spacing (H : Construction O l n A e) : Spaced O.d := by
  induction H with
  | start _ _ c => exact c.spacing O.strict
  | extend _ _ _ _ _ _ _ _ ih => exact ih

theorem Construction.bottom (H : Construction O l n A e) (large : q ≤ O.L)
    (Q : ℝ) (hq : 1 ≤ Q) (up : ∀ h : ℝ, 0 ≤ h → Smooth e O.L Q h) :
    ∀ h : ℝ, 0 ≤ h → Smooth O.d O.L (q^(n+1)*Q) h := by
  induction H generalizing Q with
  | start _ _ _ r =>
    intro h hh
    rw [pow_one]
    exact r.some.descend large hq hh (up _ (div_nonneg hh qPos.le))
  | extend _ _ _ _ _ r _ _ ih =>
    rw [pow_succ,mul_assoc]
    apply ih _ (one_le_mul_of_one_le_of_one_le (by norm_num [q]) hq)
    exact fun h hh => r.some.descend large hq hh (up _ (div_nonneg hh qPos.le))

theorem Construction.intermediate (H : Construction O l n A e) (large : q ≤ O.L)
    (j : ℕ) (hj : j ≤ n+1) (h : ℝ) (hh : 0 ≤ h) : Smooth O.d O.L (q^j) h := by
  have all {U : Type} [Fintype U] {m : ℕ} {B : Stage X U} {d : Distance U}
      (c : Construction O l m B d) (sp : Spaced d) : Smooth O.d O.L (q^(m+1)) h := by
    simpa using c.bottom large 1 le_rfl (fun _ h' => smoothOne sp _ h') h hh
  induction H with
  | start g de c r one count =>
    rcases Nat.eq_or_lt_of_le hj with eq|lt
    · rw [eq]; exact all (.start g de c r one count) r.some.spaced
    · rw [show j = 0 by omega,pow_zero]; exact smoothOne (c.spacing O.strict) _ hh
  | extend prev D g de c r one count ih =>
    rcases Nat.eq_or_lt_of_le hj with eq|lt
    · rw [eq]; exact all (.extend prev D g de c r one count) r.some.spaced
    · exact ih (by omega)

def diamCoeff := 2000*q*q

theorem Geometry.diameter (G : Geometry l) (large : 1+100*q ≤ (l:ℝ)) (x y : G.T) :
    G.O.d.D x y ≤ diamCoeff * G.O.L^2 := by
  have hl : 1 ≤ (l:ℝ) := by linarith [qPos]
  have hn : 1 ≤ l := by exact_mod_cast hl
  have top (u v) : G.e.D u v + 2 ≤ 1000*l :=
    Matching.diameter G.σ G.expansion G.fiber hn G.e id G.edgeLength u v
  obtain ⟨P⟩ := (G.construction.geometry (by rw [G.scale]; linarith [qPos])).1
  obtain ⟨w,_⟩ := P.R.p.positivePoint
  have h := P.R.back w x y
  have b := mul_le_mul_of_nonneg_left (top (P.R.map w x) (P.R.map w y))
    (pow_pos qPos (height l+1)).le
  have c := P.err
  simp only [G.scale] at c
  have power : q^height l ≤ q*l := by
    cases he : height l with
    | zero => rw [pow_zero]; exact one_le_mul_of_one_le_of_one_le (by norm_num [q]) hl
    | succ k =>
      have lk : q^k < (l:ℝ) := lt_of_not_ge (Nat.find_min (heightExists l) (by omega : k < height l))
      rw [pow_succ']; exact mul_le_mul_of_nonneg_left lk.le qPos.le
  have t := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right power qPos.le)
    (Nat.cast_nonneg l : (0:ℝ) ≤ l)
  rw [G.scale]
  unfold diamCoeff
  unfold a at c
  simp only [pow_succ] at b c h
  linarith only [b,c,h,t,hl,mul_pos (pow_pos qPos (height l)) qPos,
    mul_pos (mul_pos (pow_pos qPos (height l)) qPos) (show 0 < (l:ℝ) by linarith),
    sq_nonneg ((l:ℝ)*q)]
end Gap
