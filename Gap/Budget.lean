module
public import Gap.Padding
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Find

@[expose] public section
noncomputable section
namespace Gap
open Finset
open scoped Classical


open Real

theorem chooseScale (C : ℝ) (N : ℕ) (hc : 1 ≤ C) (hn : 2 ≤ N)
    (hn' : 1 ≤ log N) (k : ℕ) (hk : 4*C*N*log N ≤ log k) :
    ∃ l : ℕ, N ≤ l ∧ 2*C*l*log l ≤ log k ∧
      log k/log (log k) ≤ 8*C*l := by
  have pn : (2 : ℝ) ≤ N := by exact_mod_cast hn
  have pc : 0 < C := by linarith
  have hscale (y : ℝ) (hy : (N : ℝ) ≤ y) : 2*y ≤ 2*C*y*log y := by
    have h1 := hn'.trans (log_le_log (by linarith) hy)
    have h2 : 0 < y := by linarith
    nlinarith [mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2*C*y by positivity)]
  have hit : ∃ j : ℕ, log k < 2*C*((N:ℝ)+j+1)*log ((N:ℝ)+j+1) := by
    obtain ⟨j,hj⟩ := exists_nat_gt (log k)
    exact ⟨j,lt_of_lt_of_le (by linarith) (hscale _ (by linarith))⟩
  let j := Nat.find hit
  let l := N+j
  have pl : (l:ℝ) = (N:ℝ)+j := by simp [l]
  have hnl : (N:ℝ) ≤ l := by rw [pl]; simp
  have hlow : 2*C*l*log l ≤ log k := by
    by_cases hz : j = 0
    · rw [pl,hz,Nat.cast_zero,add_zero]
      linarith [hscale _ le_rfl]
    · have h := Nat.find_min hit (show j-1 < Nat.find hit from Nat.sub_lt (by omega) (by omega))
      have he : (N:ℝ) + ((j-1 : ℕ):ℝ) + 1 = l := by
        rw [Nat.cast_sub (by omega : 1 ≤ j),Nat.cast_one,pl];ring
      rw [he] at h
      exact le_of_not_gt h
  have hup : log k < 2*C*((l:ℝ)+1)*log ((l:ℝ)+1) := by rw [pl];exact Nat.find_spec hit
  refine ⟨l,by unfold l; omega,hlow,?_⟩
  have hl := (hscale _ hnl).trans hlow
  have hll : 1 < log k := by linarith
  have lt : 0 < log (log k) := log_pos hll
  have hle := log_le_log (by linarith : (0:ℝ) < l+1) (show (l:ℝ)+1 ≤ log k by linarith)
  apply (div_le_iff₀ lt).mpr
  have h1 : 2*C*((l:ℝ)+1) ≤ 8*C*l := by nlinarith
  exact hup.le.trans (mul_le_mul h1 hle (log_nonneg (by linarith)) (by positivity))

/-- A family indexed by the fiber exponent. The geometric construction must
supply this data. No bound on either optimum is a field. -/
structure Model (C : ℝ) (l : ℕ) where
  X : Type
  T : Type
  F : Type
  [fx : Fintype X]
  [ft : Fintype T]
  [ff : Fintype F]
  [nt : Nonempty T]
  [nf : Nonempty F]
  G : Instance X T
  corners : G.Corners F
  levels : ∀ f, Nonempty (G.Hierarchy f)
  x : X
  t : T
  u : T
  diff : t ≠ u
  pin : 0 < G.pins.w (x,t)
  pin' : 0 < G.pins.w (x,u)
  scale : G.L = l
  size : Fintype.card X ≤ Fintype.card T
  envelope : log (Fintype.card T) ≤ C*l*log l

def NoBranches (Y : Type) (r : ℕ) :=
  ∀ S : Fin r → Set Y, (∀ i, (S i).Nonempty) → ∃ i j, i ≠ j ∧ ¬Disjoint (S i) (S j)

theorem noBranches {Y : Type} [Fintype Y] {r : ℕ} (hr : Fintype.card Y < r) :
    NoBranches Y r := by
  intro S h
  choose f hf using h
  by_contra! hn
  have inj : Function.Injective f := by
    intro i j he
    by_contra hne
    exact Set.disjoint_left.mp (hn i j hne) (hf i) (he.symm ▸ hf j)
  have := Fintype.card_le_of_injective _ inj
  simp at this
  omega

structure Example where
  X : Type
  T : Type
  [fx : Fintype X]
  [ft : Fintype T]
  [nt : Nonempty T]
  G : Instance X T

attribute [instance] Example.fx Example.ft Example.nt

def Example.ratios (A : Example) (b : ℝ) :=
  0 < A.G.P ∧ 0 < A.G.E ∧ b ≤ A.G.I/A.G.E ∧ b ≤ A.G.I/A.G.P

theorem familyComparison (C : ℝ) (N : ℕ) (hc : 1 ≤ C) (hn : 2 ≤ N)
    (hn' : 1 ≤ log N) (family : ∀ l ≥ N, Nonempty (Model C l)) :
    ∃ c : ℝ, 0 < c ∧ ∃ k₀ : ℕ, ∀ k ≥ k₀,
      (∃ A : Example, Fintype.card A.T = k ∧ A.ratios (c*(log k/log (log k)))) ∧
      (∃ A : Example, NoBranches (A.X ⊕ A.T) k ∧ NoBranches A.T k ∧
        A.ratios (c*(log k/log (log k)))) := by
  have pc : 0 < C := by linarith
  let c := Instance.coefficient / (8*C)
  have cp : 0 < c := div_pos Instance.coeffPos (by positivity)
  obtain ⟨k₀,h₀⟩ := exists_nat_gt (max 4 (exp (4*C*N*log N)))
  refine ⟨c,cp,k₀,?_⟩
  intro k hk
  have hk' := h₀.trans_le (show (k₀ : ℝ) ≤ k by exact_mod_cast hk)
  obtain ⟨hk4,hex⟩ := max_lt_iff.mp hk'
  obtain ⟨l,hl,hu,hb⟩ := chooseScale C N hc hn hn' k
    (by simpa using (log_lt_log (exp_pos _) hex).le)
  obtain ⟨M⟩ := family l hl
  let := M.fx
  let := M.ft
  let := M.ff
  let := M.nt
  let := M.nf
  let b := c * (log k/log (log k))
  have hb' : b ≤ Instance.coefficient * M.G.L := by
    rw [M.scale]
    apply (mul_le_mul_of_nonneg_left hb cp.le).trans
    unfold c
    have h8 : 8*C ≠ 0 := by positivity
    field_simp
    exact le_rfl
  have card : 2 * Fintype.card M.T < k := by
    have hp : (0 : ℝ) < Fintype.card M.T := by exact_mod_cast Fintype.card_pos
    have ht : log 4 < log k := log_lt_log (by norm_num) hk4
    rw [show (4:ℝ) = 2*2 by norm_num,log_mul (by norm_num) (by norm_num)] at ht
    have h : log (2 * Fintype.card M.T) < log k := by
      rw [log_mul (by norm_num) hp.ne']
      linarith [M.envelope]
    exact_mod_cast (log_lt_log_iff (by positivity) (by linarith)).mp h
  obtain ⟨hp,he,ie,ip⟩ := M.G.comparison M.corners M.levels M.x M.t M.u M.diff M.pin M.pin'
  have hE := hb'.trans ie
  have hP := hb'.trans ip
  constructor
  · let U := Fin (k - Fintype.card M.T)
    let G := M.G.pad M.t U
    refine ⟨⟨M.X,M.T ⊕ U,G⟩,?_,?_⟩
    · simp [U];omega
    obtain ⟨ii,ee,pp⟩ := M.G.padding M.t U
    have pp' : 0 < G.P := hp.trans_le pp
    have ee' := pp'.trans_le G.order.1
    have pn : (2:ℝ) ≤ N := by exact_mod_cast hn
    have hln : 1 ≤ log k := by
      have hh : 1 ≤ C*(N:ℝ) := by nlinarith
      have hf := (log_lt_log (exp_pos _) hex)
      rw [log_exp] at hf
      nlinarith [mul_le_mul_of_nonneg_right hh (by linarith : 0 ≤ log N)]
    have bb : 0 ≤ b := mul_nonneg cp.le
      (div_nonneg (log_nonneg (by linarith)) (log_nonneg hln))
    have h : b * G.E ≤ G.I := (mul_le_mul_of_nonneg_left ee bb).trans
      (((le_div_iff₀ he).mp hE).trans ii)
    exact ⟨pp',ee',(le_div_iff₀ ee').mpr h,(le_div_iff₀ pp').mpr
      ((mul_le_mul_of_nonneg_left G.order.1 bb).trans h)⟩
  · exact ⟨⟨M.X,M.T,M.G⟩,noBranches (by simp; have := M.size; omega),
      noBranches (by simp;omega),hp,he,hE,hP⟩
end Gap
