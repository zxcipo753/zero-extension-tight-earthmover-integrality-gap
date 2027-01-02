module
public import Gap.Smoothing

@[expose] public section
noncomputable section
namespace Gap
open Finset Real
open scoped Classical

variable {X T F Y Z : Type} [Fintype X] [Fintype T] [Fintype F] [Nonempty F]

structure OneLevel (e : Distance Y) (F : Type) (L : ℝ) where
  Ω : Type
  [fo : Fintype Ω]
  sets : ((F ⊕ F) → Y) → Partition (F ⊕ F) Ω
  sd : ∀ f w x y, (sets f).part w x = (sets f).part w y → e.D (f x) (f y) ≤ 1002*L
  ss : ∀ f x y, L * (sets f).sep x y ≤ 40960 * e.D (f x) (f y)
  balls : Y → Partition Y Ω
  bd : ∀ t w x y, e.D x t ≤ 32*(a*L)+3 → e.D y t ≤ 32*(a*L)+3 →
    (balls t).part w x = (balls t).part w y → e.D x y ≤ a*L/8
  bs : ∀ t x y, e.D x t ≤ 32*(a*L)+3 → e.D y t ≤ 32*(a*L)+3 →
    (a*L) * (balls t).sep x y ≤ 40960 * e.D x y

attribute [instance] OneLevel.fo

def Counts (v w l : ℕ) := ∃ m ≤ 100*v, w = (v + (steps-1)*m) * 2^l

theorem Counts.upper {v w l : ℕ} (h : Counts v w l) : (w:ℝ) ≤ v * enlargement l := by
  obtain ⟨_,a,b⟩ := h
  exact subdivisionCount a b

theorem Counts.lower {v w l : ℕ} (h : Counts v w l) : v ≤ w := by
  obtain ⟨m,_,rfl⟩ := h
  exact (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_right _ (by positivity))

inductive Construction (O : Origin X T F) (l : ℕ) :
    {Y : Type} → [Fintype Y] → ℕ → Stage X Y → Distance Y → Prop
  | start (e : Distance X) (de : O.dist = e.D)
      (c : Chart O.d e O.L) (ret : Nonempty (ReturnMap c F)) (one : OneLevel O.d F O.L)
      (count : Counts (Fintype.card X) (Fintype.card T) l) :
      Construction O l 0 (Stage.start O.adj O.dist) e
  | extend {Y Z : Type} [Fintype Y] [Fintype Z] {n : ℕ} {A : Stage X Y} {e : Distance Y}
      (prev : Construction O l n A e) (D : A.Division Z F) (g : Distance Z)
      (de : D.dist = g.D) (c : Chart e g O.L) (ret : Nonempty (ReturnMap c F)) (one : OneLevel e F O.L)
      (count : Counts (Fintype.card Z) (Fintype.card Y) l) :
      Construction O l (n+1) D.up g

namespace Construction
variable {O : Origin X T F} {l n : ℕ} [Fintype Y] {A : Stage X Y} {e : Distance Y}

theorem chain (h : Construction O l n A e) : Stage.Chain F O.adj O.dist n A := by
  induction h with
  | start => exact .base
  | extend _ D _ _ _ _ _ _ ih => exact .more ih D

theorem metric (h : Construction O l n A e) : A.dist = e.D := by
  cases h with
  | start _ de => exact de
  | extend _ _ _ de => exact de

theorem volume (h : Construction O l n A e) :
    Fintype.card X ≤ Fintype.card T ∧
    (Fintype.card T:ℝ) ≤ Fintype.card Y * (enlargement l)^(n+1) := by
  induction h with
  | start _ _ _ _ _ count => exact ⟨count.lower,by simpa using count.upper⟩
  | extend _ _ _ _ _ _ _ count ih =>
    refine ⟨ih.1,ih.2.trans ?_⟩
    have he : 0 < enlargement l := by unfold enlargement; have := qPos; positivity
    rw [pow_succ' _ (_+1),← mul_assoc]
    exact mul_le_mul_of_nonneg_right count.upper (pow_pos he _).le

theorem geometry (h : Construction O l n A e) (large : q ≤ O.L) :
    Nonempty (Projection O.d e O.L (n+1)) ∧
    ∀ j ≤ n, Nonempty (Stage.LocalData O.d F (q^j * O.L)) := by
  induction h with
  | start e _ c _ one _ =>
    let P := Projection.initial O.d O.L
    refine ⟨⟨P.advance c large⟩,?_⟩
    intro j hj
    have : j = 0 := by omega
    subst j
    exact ⟨P.data O.length one.sets one.sd one.ss one.balls one.bd one.bs⟩
  | extend _ _ _ _ c _ one _ ih =>
    obtain ⟨⟨P⟩,geom⟩ := ih
    refine ⟨⟨P.advance c large⟩,?_⟩
    intro j hj
    rcases Nat.eq_or_lt_of_le hj with rfl|hj
    · exact ⟨P.data O.length one.sets one.sd one.ss one.balls one.bd one.bs⟩
    · exact geom j (by omega)
end Construction

/-- A geometric instance at a prescribed fiber exponent. -/
structure Geometry (l : ℕ) where
  X : Type
  T : Type
  F : Type
  [fx : Fintype X]
  [ft : Fintype T]
  [ff : Fintype F]
  [nt : Nonempty T]
  [nf : Nontrivial F]
  fiber : Fintype.card F = 2^l
  O : Origin X T F
  scale : O.L = l
  A : Stage X (F ⊕ F)
  e : Distance (F ⊕ F)
  construction : Construction O l (height l) A e
  σ : Copies → Equiv.Perm F
  expansion : Matching.expands σ
  top : ∀ i, A.adj (Matching.endL i) (Matching.endR σ i)
  edgeLength : ∀ i, e.D (Matching.endL i) (Matching.endR σ i) ≤ 1
  paths : unitMetric e (fun x y => ∃ i, Matching.move σ (some i) x = y)

attribute [instance] Geometry.fx Geometry.ft Geometry.ff Geometry.nt Geometry.nf

def Geometry.asTower {l : ℕ} (G : Geometry l) (hl : 1 + 100*q ≤ (l:ℝ)) :
    Tower 8 l := by
  have large : q ≤ G.O.L := by rw [G.scale]; linarith [qPos]
  have size := G.construction.volume.1
  have bound := G.construction.volume.2
  have env : log (Fintype.card G.T) ≤ 8*l*log l := by
    apply logEnvelope (by positivity) (by linarith [show 4 ≤ q by norm_num [q]]) hl
    rw [Fintype.card_sum,G.fiber,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,← two_mul] at bound
    exact bound
  refine {
            X := G.X
            T := G.T
            F := G.F
            O := G.O
            n := height l
            A := G.A
            chain := G.construction.chain
            σ := G.σ
            expansion := G.expansion
            top := G.top
            nonneg := ?_
            cap := ?_
            localData := (G.construction.geometry large).2
            scale := G.scale
            height := G.scale.trans_le (heightLower _)
            size := size
            envelope := env }
  · rw [G.construction.metric]
    exact G.e.pos
  · rw [G.construction.metric,G.scale]
    exact Matching.distanceCap _ G.fiber G.e G.paths

theorem Geometry.tower {l : ℕ} (G : Geometry l) (hl : 1 + 100*q ≤ (l:ℝ)) :
    Nonempty (Tower 8 l) := ⟨G.asTower hl⟩

theorem geometricComparison (N : ℕ) (family : ∀ l ≥ N, Nonempty (Geometry l)) :
    ∃ c : ℝ, 0 < c ∧ ∃ k₀ : ℕ, ∀ k ≥ k₀,
      (∃ A : Example, Fintype.card A.T = k ∧ A.ratios (c * rateTwo k)) ∧
      (∃ A : Example, A.excludes k ∧ A.ratios (c * rateTwo k)) := by
  obtain ⟨m,hm⟩ := exists_nat_gt (max (exp 1) (1+100*q))
  have h : max (exp 1) (1+100*q) < ((max N m : ℕ):ℝ) :=
    hm.trans_le (by exact_mod_cast le_max_right N m)
  obtain ⟨e,b⟩ := max_lt_iff.mp h
  have hh : 2 ≤ max N m := by
    have : (2:ℝ) ≤ (max N m:ℕ) := by linarith [show 4 ≤ q by norm_num [q]]
    exact_mod_cast this
  apply towerComparison 8 (max N m) (by norm_num) hh
    (by simpa using (log_lt_log (exp_pos _) e).le)
  intro l hl
  exact (family l ((le_max_left _ _).trans hl)).some.tower
    (b.le.trans (by exact_mod_cast hl))
end Gap
