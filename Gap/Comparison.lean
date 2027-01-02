module
public import Gap.LP

@[expose] public section
noncomputable section
namespace Gap
open Finset
open scoped Classical


variable {X T F : Type} [Fintype X] [Fintype T] [Nonempty T] [Fintype F] [Nonempty F]

namespace Instance
variable (G : Instance X T)

/-- A numbering of each corner fiber. -/
structure Corners (F : Type) [Fintype F] where
  point : X → F → T
  walk : ∀ e, 0 < G.edges.w e → ∃ σ : Equiv.Perm F, ∀ i,
    G.d.D (point e.1 i) (point e.2 (σ i)) ≤ q
  diameter : ∀ e, 0 < G.pins.w e → ∀ i, G.d.D (point e.1 i) e.2 ≤ 1000*G.L

omit [Nonempty T] in
theorem cheap (C : G.Corners F) : G.E ≤ q + 1000 := by
  let p := Law.uniform F
  let μ := fun x => p.bind fun i => Law.atom (C.point x i)
  apply G.fractional μ
  · intro e he
    obtain ⟨σ,hσ⟩ := C.walk e he
    refine ⟨Plan.coupled p (C.point e.1) (fun i => C.point e.2 (σ i)) ?_ ?_,?_⟩
    · intro f; simp [μ]
    · intro f
      simp only [μ,Law.bind_avg,Law.atom_avg]
      exact Equiv.sum_comp σ (fun i => (1 : ℝ) / Fintype.card F * f (C.point e.2 i))
    · simp only [Plan.price,Plan.coupled,Law.bind_avg,Law.atom_avg]
      exact p.upper hσ
  · intro e he
    refine ⟨Plan.coupled p (C.point e.1) (fun _ => e.2) ?_ ?_,?_⟩
    · intro f; simp [μ]
    · intro f; simp
    · simp only [Plan.price,Plan.coupled,Law.bind_avg,Law.atom_avg]
      exact p.upper (C.diameter e he)

/-- Incidence and marginal identities tying the edge experiments to a fixed map. -/
structure Hierarchy (f : X → T) where
  V : Type
  IEdge : Type
  Ω : Type
  [fv : Fintype V]
  [fe : Fintype IEdge]
  [fo : Fintype Ω]
  n : ℕ
  s : ℝ
  scale : G.L * G.L ≤ s
  R : Segment T IEdge
  B : Bundle V IEdge
  ν : V → Law T
  internal : R.Internal B ν
  children : ∀ i, Built G.d n s (R.child i)
  sets : SmallSets G.d V Ω s
  balls : Balls G.d Ω (a*s)
  vertices : B.v.bind ν = G.pins.bind (fun e => Law.atom (f e.1))
  edges : ∀ k, G.L * R.load k = s * G.edges.avg (fun e => k (f e.1) (f e.2))
  separated : q*s/32 ≤ G.pins.avg (fun e => G.pins.avg fun e' => G.d.D e.2 e'.2)

theorem integralLower (f : X → T) (H : G.Hierarchy f) :
    G.L * fee / 101 ≤ G.integral f := by
  let := H.fv
  let := H.fe
  let := H.fo
  have hl := G.length
  have hs := lt_of_lt_of_le (mul_pos hl hl) H.scale
  let b := G.edges.avg (fun e => G.d.D (f e.1) (f e.2))
  let w := G.pins.avg (fun e => G.d.D (f e.1) e.2)
  have hb : 0 ≤ b := G.edges.lower fun _ => G.d.pos _ _
  have hw : 0 ≤ w := G.pins.lower fun _ => G.d.pos _ _
  change _ ≤ b + w / G.L
  by_cases cheapPins : w < q*H.s/128
  · have wide : a*(q*H.s) ≤ G.d.F (H.B.v.bind H.ν) := by
      rw [H.vertices]
      apply rootSpread G.d G.pins (fun e => e.2) (fun e => f e.1) hs H.separated
      simp_rw [G.d.symm _ (f _)]
      exact cheapPins
    have hh := H.R.rootBound G.d hs H.sets H.balls H.B H.ν H.internal H.children wide
    have he : G.L * H.R.load G.d.D = H.s * b := H.edges _
    have h1 := mul_le_mul_of_nonneg_left hh hl.le
    have h2 : G.L * fee ≤ 101 * b := by
      apply le_of_mul_le_mul_left _ hs
      linarith only [h1,he]
    linarith [div_nonneg hw hl.le]
  · apply le_add_of_nonneg_of_le hb
    apply (le_div_iff₀ hl).mpr
    have hq : fee / 101 ≤ q/128 := by norm_num [fee,q,a]
    linarith only [mul_le_mul_of_nonneg_right hq (mul_pos hl hl).le,
      mul_le_mul_of_nonneg_left H.scale (show 0 ≤ q by norm_num [q]),cheapPins]

theorem lower (H : ∀ f, Nonempty (G.Hierarchy f)) : G.L * fee / 101 ≤ G.I := by
  obtain ⟨t⟩ := ‹Nonempty T›
  refine le_csInf (s := Set.range G.integral) ⟨_,fun _ => t,rfl⟩ ?_
  rintro _ ⟨f,rfl⟩
  exact G.integralLower f (H f).some

def coefficient := fee / (101 * (q + 1000))
theorem coeffPos : 0 < coefficient :=
  div_pos feePos (by norm_num [q])

theorem comparison (C : G.Corners F) (H : ∀ f, Nonempty (G.Hierarchy f))
    (x : X) (t u : T) (hne : t ≠ u)
    (ht : 0 < G.pins.w (x,t)) (hu : 0 < G.pins.w (x,u)) :
    0 < G.P ∧ 0 < G.E ∧ coefficient * G.L ≤ G.I/G.E ∧ coefficient * G.L ≤ G.I/G.P := by
  have hp := G.positive x t u hne ht hu
  have he := hp.trans_le G.order.1
  have h : coefficient * G.L * (q+1000) = G.L*fee/101 := by
    unfold coefficient q; ring
  have h1 := (mul_le_mul_of_nonneg_left (G.cheap C) (mul_pos coeffPos G.length).le).trans
    (h.trans_le (G.lower H))
  exact ⟨hp,he,(le_div_iff₀ he).mpr h1,(le_div_iff₀ hp).mpr
    ((mul_le_mul_of_nonneg_left G.order.1 (mul_pos coeffPos G.length).le).trans h1)⟩
end Instance
end Gap
