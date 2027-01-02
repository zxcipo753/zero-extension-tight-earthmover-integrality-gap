module
public import Gap.Budget

@[expose] public section
noncomputable section
namespace Gap
open Real Sum
open scoped Classical

variable {Y X T : Type}

structure Graph (Y : Type) where
  adj : Y → Y → Prop
  symm : ∀ x y, adj x y → adj y x
  loopless : ∀ x, ¬ adj x x

namespace Graph
variable (g : Graph Y)

def cliqueMinor (r : ℕ) : Prop :=
  ∃ S : Fin r → Set Y, (∀ i, (S i).Nonempty) ∧
    (∀ i j, i ≠ j → Disjoint (S i) (S j)) ∧
    (∀ i, ∀ x ∈ S i, ∀ y ∈ S i,
      Relation.ReflTransGen (fun u v => u ∈ S i ∧ v ∈ S i ∧ g.adj u v) x y) ∧
    ∀ i j, i ≠ j → ∃ x ∈ S i, ∃ y ∈ S j, g.adj x y

theorem exclude {r : ℕ} (h : NoBranches Y r) : ¬g.cliqueMinor r := by
  rintro ⟨S,hn,hd,_⟩
  obtain ⟨i,j,hij,hnj⟩ := h S hn
  exact hnj (hd i j hij)

inductive Walk (w : Y → Y → ℝ) (x : Y) : Y → ℝ → Prop
  | nil : Walk w x x 0
  | snoc {y z : Y} {b : ℝ} : Walk w x y b → g.adj y z → Walk w x z (b + w y z)

def realizes (d : Distance Y) : Prop :=
  (∀ x y, g.adj x y → 0 < d.D x y) ∧
  ∀ x y, IsLeast {b | g.Walk d.D x y b} (d.D x y)

def complete (Y : Type) : Graph Y :=
  ⟨fun x y => x ≠ y,fun _ _ h => Ne.symm h,fun _ h => h rfl⟩

theorem shortest (d : Distance Y) (strict : ∀ x y, x ≠ y → 0 < d.D x y) :
    (complete Y).realizes d := by
  refine ⟨strict,?_⟩
  intro x y
  constructor
  · by_cases h : x = y
    · subst y
      rw [d.refl]
      exact Walk.nil
    · simpa using (Walk.snoc (g := complete Y) (w := d.D) (x := x)
        (y := x) (z := y) Walk.nil h)
  · intro b hb
    change (complete Y).Walk d.D x y b at hb
    induction hb with
    | nil => exact (d.refl _).le
    | @snoc u v b _ _ ih => exact (d.tri x u v).trans (add_le_add_left ih _)
end Graph

variable [Fintype X] [Fintype T]

def Instance.weight (G : Instance X T) : X ⊕ T → X ⊕ T → ℝ
  | inl x, inl y => G.edges.w (x,y) + G.edges.w (y,x)
  | inl x, inr t | inr t, inl x => G.pins.w (x,t) / G.L
  | inr _, inr _ => 0

def Instance.support (G : Instance X T) : Graph (X ⊕ T) where
  adj x y := x ≠ y ∧ 0 < G.weight x y
  symm x y h := by
    refine ⟨Ne.symm h.1,?_⟩
    have : G.weight y x = G.weight x y := by cases x <;> cases y; exact add_comm _ _; rfl; rfl; rfl
    exact this.symm ▸ h.2
  loopless _ h := h.1 rfl

def Example.excludes (A : Example) (r : ℕ) : Prop :=
  ¬A.G.support.cliqueMinor r ∧
    ∃ g : Graph A.T, g.realizes A.G.d ∧ ¬g.cliqueMinor r

theorem Example.exclude (A : Example) {r : ℕ}
    (hc : NoBranches (A.X ⊕ A.T) r) (ht : NoBranches A.T r) : A.excludes r :=
  ⟨A.G.support.exclude hc,Graph.complete _,Graph.shortest _ A.G.strict,
    (Graph.complete _).exclude ht⟩

def logTwo (x : ℝ) := log x / log ((2 : ℕ) : ℝ)
def rateTwo (k : ℕ) := logTwo k / logTwo (logTwo k)

theorem baseChange (k : ℕ) (hk : 1 < log k) : rateTwo k ≤ log k / log (log k) := by
  have hp : 0 < log 2 := log_pos (by norm_num)
  have h1 : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hk' : 0 < log k := by linarith
  have h2 : log k ≤ log k / log 2 := (le_div_iff₀ hp).mpr (by nlinarith)
  unfold rateTwo logTwo
  rw [show ((2 : ℕ) : ℝ) = 2 by norm_num]
  rw [div_div_div_cancel_right₀ hp.ne']
  exact div_le_div_of_nonneg_left hk'.le (log_pos hk) (log_le_log hk' h2)

theorem Example.weaken (A : Example) {x y : ℝ} (h : A.ratios y) (le : x ≤ y) : A.ratios x :=
  ⟨h.1,h.2.1,le.trans h.2.2.1,le.trans h.2.2.2⟩

theorem graphComparison (C : ℝ) (N : ℕ) (hc : 1 ≤ C) (hn : 2 ≤ N)
    (hn' : 1 ≤ log N) (family : ∀ l ≥ N, Nonempty (Model C l)) :
    ∃ c : ℝ, 0 < c ∧ ∃ k₀ : ℕ, ∀ k ≥ k₀,
      (∃ A : Example, Fintype.card A.T = k ∧ A.ratios (c * rateTwo k)) ∧
      (∃ A : Example, A.excludes k ∧ A.ratios (c * rateTwo k)) := by
  obtain ⟨c,cp,n,h⟩ := familyComparison C N hc hn hn' family
  obtain ⟨m,hm⟩ := exists_nat_gt (exp 1)
  refine ⟨c,cp,max n m,?_⟩
  intro k hk
  obtain ⟨⟨A,ha,ar⟩,⟨B,hb,ht,br⟩⟩ := h k (max_le_iff.mp hk).1
  have h1 : exp 1 < k := hm.trans_le (by exact_mod_cast (max_le_iff.mp hk).2)
  have h2 : 1 < log k := by simpa using log_lt_log (exp_pos _) h1
  have le := mul_le_mul_of_nonneg_left (baseChange k h2) cp.le
  exact ⟨⟨A,ha,A.weaken ar le⟩,⟨B,B.exclude hb ht,B.weaken br le⟩⟩
end Gap
