module
public import Gap.Height

@[expose] public section
noncomputable section
namespace Gap
open Finset
open scoped Classical

variable {T U F : Type} [Fintype T] [Fintype U] [Fintype F] [Nonempty F]
variable {d : Distance T} {e : Distance U} {L h Q : ℝ}

def surcharge (d : Distance T) (h : ℝ) (x y : T) :=
  d.D x y + if x = y then 0 else h

/-- A transport plan tested against an arbitrary cost function. -/
def Ships (p r : Law T) (c : T → T → ℝ) (b : ℝ) :=
  ∃ π : Plan p r, π.joint.avg (fun z => c z.1 z.2) ≤ b

theorem Ships.weaken {p r : Law T} {c : T → T → ℝ} {b b' : ℝ}
    (a : Ships p r c b) (le : b ≤ b') : Ships p r c b' := by
  obtain ⟨π,hπ⟩ := a
  exact ⟨π,hπ.trans le⟩

theorem shipMix {I : Type} [Fintype I] (w : Law I) (f g : I → Law T)
    {c : T → T → ℝ} (b : I → ℝ) (a : ∀ i, Ships (f i) (g i) c (b i)) :
    Ships (w.bind f) (w.bind g) c (w.avg b) := by
  choose π cost using a
  let r : Plan (w.bind f) (w.bind g) :=
    ⟨w.bind (fun i => (π i).joint),fun k => by simp only [Law.bind_avg,Plan.fst],
      fun k => by simp only [Law.bind_avg,Plan.snd]⟩
  refine ⟨r,?_⟩
  simp only [r,Law.bind_avg]
  exact w.mono cost

theorem shipCompose {p r : Law U} {c : T → T → ℝ} {b : U → U → ℝ}
    {a : ℝ} (K : U → Law T) (k : ℝ) (hk : 0 ≤ k)
    (act : ∀ x y, Ships (K x) (K y) c (k * b x y))
    (π : Ships p r b a) : Ships (p.bind K) (r.bind K) c (k*a) := by
  obtain ⟨ρ,hρ⟩ := π
  have m := shipMix ρ.joint (fun z => K z.1) (fun z => K z.2)
    (fun z => k * b z.1 z.2) (fun z => act z.1 z.2)
  have fst : ρ.joint.bind (fun z => K z.1) = p.bind K := by
    apply Law.byAvg
    intro f
    rw [Law.bind_avg,Law.bind_avg]
    exact ρ.fst (fun x => (K x).avg f)
  have snd : ρ.joint.bind (fun z => K z.2) = r.bind K := by
    apply Law.byAvg
    intro f
    rw [Law.bind_avg,Law.bind_avg]
    exact ρ.snd (fun x => (K x).avg f)
  rw [fst,snd,Law.mul] at m
  exact m.weaken (mul_le_mul_of_nonneg_left hρ hk)

def Smooth (d : Distance T) (L Q h : ℝ) :=
  ∃ K : T → Law T,
    (∀ x y, Ships (K x) (K y) (surcharge d h) ((1+h/Q)*d.D x y)) ∧
    (∀ x, (K x).avg (fun y => d.D x y) ≤ 2000*(Q-1)*L)

def Spaced (e : Distance U) := ∀ x y, x ≠ y → 1 ≤ e.D x y


theorem smoothOne (sp : Spaced e) (L : ℝ) (hh : 0 ≤ h) : Smooth e L 1 h := by
  refine ⟨Law.atom,fun x y => ⟨Plan.atoms x y,?_⟩,fun x => by simp [e.refl]⟩
  simp only [Plan.atoms,Law.atom_avg,surcharge,div_one]
  split
  · subst y; simp [e.refl]
  · rename_i ne; nlinarith [sp x y ne]

/-- Corner transport and the common random projection at a single lift. -/
structure ReturnMap (C : Chart d e L) (F : Type) where
  point : U → F → T
  fixed : ∀ w x i, C.image w (point x i) = x
  perm : ∀ x y, ∃ σ : Equiv.Perm F, ∀ i, d.D (point x i) (point y (σ i)) ≤ q*e.D x y
  spaced : Spaced e

namespace ReturnMap
variable {C : Chart d e L} (A : ReturnMap C F)

def cloud (x : U) := (Law.uniform F).bind fun i => Law.atom (A.point x i)

omit [Fintype U] in
theorem carries (x y : U) :
    Ships (A.cloud x) (A.cloud y) (surcharge d h) (q * surcharge e (h/q) x y) := by
  obtain ⟨σ,hσ⟩ : ∃ σ : Equiv.Perm F, ∀ i,
      surcharge d h (A.point x i) (A.point y (σ i)) ≤ q * surcharge e (h/q) x y := by
    by_cases eq : x = y
    · subst y; exact ⟨Equiv.refl _,fun i => by simp [surcharge,d.refl,e.refl]⟩
    obtain ⟨σ,hσ⟩ := A.perm x y
    refine ⟨σ,fun i => ?_⟩
    have ne : A.point x i ≠ A.point y (σ i) := by
      intro a
      have hh := congrArg (C.image 0) a
      rw [A.fixed,A.fixed] at hh
      exact eq hh
    rw [surcharge,surcharge,ite_eq_right ne,ite_eq_right eq,mul_add,
      mul_div_cancel₀ _ qPos.ne']
    exact add_le_add_left (hσ i) _
  refine ⟨Plan.coupled (Law.uniform F) (A.point x) (fun i => A.point y (σ i)) ?_ ?_,?_⟩
  · intro f; simp [cloud]
  · intro f
    simp only [cloud,Law.bind_avg,Law.atom_avg]
    exact Equiv.sum_comp σ (fun i => (1:ℝ) / Fintype.card F * f (A.point y i))
  · simp only [Plan.coupled,Law.bind_avg,Law.atom_avg]
    exact Law.upper _ hσ

include A in
theorem descend (hl : q ≤ L) (hq : 1 ≤ Q) (hh : 0 ≤ h)
    (S : Smooth e L Q (h/q)) : Smooth d L (q*Q) h := by
  obtain ⟨K,act,near⟩ := S
  let p := Law.uniform (Fin steps)
  let k := fun x w => (K (C.image w x)).bind A.cloud
  refine ⟨fun x => p.bind (k x),?_,?_⟩
  · intro x y
    have m := shipMix p (k x) (k y) _ (fun w =>
      shipCompose A.cloud q qPos.le (fun u v => A.carries u v)
        (act (C.image w x) (C.image w y)))
    rw [Law.mul,Law.mul,div_div] at m
    apply m.weaken
    have a := C.fixedRound.contraction x y
    change q * p.avg _ ≤ _ at a
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left a (by have := qPos; positivity)
  · intro x
    rw [Law.bind_avg]
    apply p.upper
    intro w
    simp only [k,cloud,Law.bind_avg,Law.atom_avg]
    let u := C.image w x
    have m := (K u).mono (f := fun y => (Law.uniform F).avg (fun i => d.D x (A.point y i)))
      (g := fun y => q * e.D u y + (1000*L+2*q)) (fun y => (Law.uniform F).upper fun i => by
        have a := C.fixedRound.back w x (A.point y i)
        change _ ≤ q * e.D u (C.image w _) + _ at a
        rw [A.fixed] at a
        exact a)
    rw [Law.add,Law.const,Law.mul] at m
    apply m.trans
    have b := mul_le_mul_of_nonneg_left (near u) qPos.le
    unfold q at hl b ⊢
    linarith
end ReturnMap
end Gap
