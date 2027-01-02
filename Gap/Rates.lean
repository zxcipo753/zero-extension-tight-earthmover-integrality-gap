module
public import Gap.Weighted

@[expose] public section
noncomputable section
namespace Gap
open Finset Sum Real
open scoped Classical

theorem rateFacts {k : ℕ} (hk : 4 ≤ k) :
    0 < rateTwo k ∧ rateTwo k ≤ 2*log k ∧ Round.F k ≤ 4*rateTwo k := by
  have hk' : 4 ≤ (k:ℝ) := by exact_mod_cast hk
  let u := logb 2 k
  let v := logb 2 (2+k)
  have two : 2 ≤ u := by
    have b := logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num : (0:ℝ) < 4) hk'
    rw [show (4:ℝ) = 2^2 by norm_num,logb_pow,logb_self_eq_one (by norm_num : (1:ℝ) < 2)] at b
    simpa using b
  have uv : u ≤ v := logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)
  have vu : v ≤ 2*u := by
    have b := logb_le_logb_of_le (b := 2) (by norm_num) (show (0:ℝ) < 2+k by linarith)
      (show 2+(k:ℝ) ≤ (k:ℝ)^2 by nlinarith)
    rw [logb_pow] at b
    simpa [u,v] using b
  have den := Round.logb_two_ge_one two
  have up : logb 2 u ≤ 2*u := by
    rw [logb,div_le_iff₀ (log_pos (by norm_num))]
    nlinarith [log_le_sub_one_of_pos (show 0 < u by linarith),Round.half_le_log_two]
  have du : logb 2 u ≤ logb 2 (2+v) :=
    logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)
  change 0 < u/logb 2 u ∧ u/logb 2 u ≤ 2*log k ∧ 1+v/logb 2 (2+v) ≤ 4*(u/logb 2 u)
  have hu : 0 < logb 2 u := by linarith
  refine ⟨div_pos (by linarith) hu,?_,?_⟩
  · apply (div_le_self (by linarith : 0 ≤ u) den).trans
    unfold u
    rw [logb,div_le_iff₀ (log_pos (by norm_num))]
    nlinarith [Round.half_le_log_two,log_pos (show 1 < (k:ℝ) by linarith)]
  · have h := div_le_div_of_nonneg_left (by linarith : 0 ≤ v) hu du
    apply (add_le_add le_rfl h).trans
    field_simp
    linarith

def admissible (k : ℕ) (R : ℝ) (A : Problem) := Fintype.card A.T = k ∧ Aspect A.d R

def joint (c : ℝ) (k : ℕ) (R : ℝ) (A : Problem) :=
  admissible k R A ∧ 0 < A.P ∧ 0 < A.E ∧
  c * min (rateTwo k) (√R) ≤ A.I/A.E ∧ c * min (rateTwo k) R ≤ A.I/A.P

theorem upperRates {k : ℕ} {R : ℝ} (hk : 4 ≤ k) (hr : 1 ≤ R)
    (A : Problem) (a : admissible k R A) :
    (0 < A.E → A.I/A.E ≤ 1728*min (rateTwo k) (√R)) ∧
    (0 < A.P → A.I/A.P ≤ 1728*min (rateTwo k) R) := by
  obtain ⟨b,p,e⟩ := A.comparisons hr a.2
  rw [a.1] at b
  have hl := (rateFacts hk).2.2
  have f := Round.F_pos (Nat.cast_nonneg k)
  rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 1728),
    mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 1728)]
  constructor
  · intro he
    apply le_min
    · apply (div_le_iff₀ he).mpr
      exact b.trans ((mul_le_mul_of_nonneg_left A.earthOrder (by positivity : 0 ≤ 432*Round.F k)).trans
        (mul_le_mul_of_nonneg_right (by linarith) he.le))
    · exact ((div_le_iff₀ he).mpr e).trans (by linarith [sqrt_nonneg R])
  · intro hp
    exact le_min (((div_le_iff₀ hp).mpr b).trans (by linarith))
      (((div_le_iff₀ hp).mpr p).trans (by linarith))

def discrete (T : Type) : Distance T where
  D x y := bit (x ≠ y)
  refl x := by simp [bit]
  symm x y := by rw [ne_comm]
  tri x y z := by
    unfold bit
    by_cases a : x = y
    · subst y; simp
    by_cases b : y = z
    · subst z; simp
    simp [a,b]; split <;> norm_num

def singleEdge (k : ℕ) (hk : 4 ≤ k) : Problem where
  X := Unit
  T := Fin k
  nt := ⟨⟨0,by omega⟩⟩
  J := Unit
  d := discrete _
  strict x y ne := by simp [discrete,bit,ne]
  left _ := inr ⟨0,by omega⟩
  right _ := inr ⟨1,by omega⟩
  w _ := 1
  pos _ := zero_le_one

theorem boundedCase {k : ℕ} {R c : ℝ} (hk : 4 ≤ k) (hr : 1 ≤ R)
    (hc : 0 < c) (small : c*min (rateTwo k) R ≤ 1) :
    joint c k R (singleEdge k hk) := by
  let A := singleEdge k hk
  let x : Fin k := ⟨0,by omega⟩
  let y : Fin k := ⟨1,by omega⟩
  have ne : x ≠ y := by simp [x,y]
  have xy : (discrete (Fin k)).D x y = 1 := by simp [discrete,bit,ne]
  have i (f) : A.integral f = 1 := by
    change (∑ _ : Unit, (1:ℝ) * (discrete (Fin k)).D x y) = 1
    simp [xy]
  have e (μ) : A.earth μ = 1 := by
    change (∑ _ : Unit, (1:ℝ) * Plan.W (discrete (Fin k)) (Law.atom x) (Law.atom y)) = 1
    simp [Plan.W_atoms,xy]
  have p (m : A.feasible) : A.metric m = 1 := by
    have b : m.val.D (inr x) (inr y) = 1 := (m.property x y).trans xy
    change (∑ _ : Unit, (1:ℝ) * m.val.D (inr x) (inr y)) = 1
    simp [b]
  let g := Sum.elim (fun _ : A.X => x) id
  have : Nonempty A.feasible := ⟨⟨⟨fun u v => A.d.D (g u) (g v),fun _ => A.d.refl _,
    fun _ _ => A.d.symm _ _,fun _ _ _ => A.d.tri _ _ _⟩,fun _ _ => rfl⟩⟩
  have val {Y : Type} [Nonempty Y] (f : Y → ℝ) (hf : ∀ x, f x = 1) : sInf (Set.range f) = 1 := by
    rw [show f = fun _ => 1 from funext hf,Set.range_const,csInf_singleton]
  have hi : A.I = 1 := val _ i
  have : Nonempty (Law A.T) := ⟨Law.atom x⟩
  have he : A.E = 1 := val _ e
  have hp : A.P = 1 := val _ p
  refine ⟨⟨Fintype.card_fin _,1,one_pos,?_,?_⟩,?_⟩
  · intro u v h; change 1 ≤ bit (u ≠ v); simp [bit,h]
  · intro u v
    rw [one_mul]
    exact (bit_le_one _).trans hr
  · have sq : √R ≤ R := by nlinarith [sq_sqrt (by linarith : 0 ≤ R)]
    change 0 < A.P ∧ 0 < A.E ∧ _ ≤ A.I/A.E ∧ _ ≤ A.I/A.P
    rw [hp,he,hi,div_one]
    exact ⟨one_pos,one_pos,(mul_le_mul_of_nonneg_left (min_le_min le_rfl sq) hc.le).trans small,small⟩
end Gap
