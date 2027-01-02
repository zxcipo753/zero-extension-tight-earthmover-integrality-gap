module
public import Gap.GapTheorem

@[expose] public section
noncomputable section
namespace Gap
open Finset
open scoped Classical
namespace Network
variable {V E F U : Type} [Fintype V] [Nonempty V] [Fintype E] [Fintype F] [Nonempty F]
  [Width] {l n j : ℕ}

/-- A history records the actual permutation choices, starting at the
two-fiber graph. Each step retains the two conclusions of the lift lemma. -/
inductive History (F : Type) [Fintype F] (l : ℕ) :
    {V E : Type} → [Fintype V] → [Nonempty V] → [Fintype E] →
      ℕ → (G : Network V E) → Paths G.adj → Prop
  | root [Nonempty F] (σ : Copies → Equiv.Perm F) (ex : Matching.expands σ)
      (sp : (top σ).localSparse l) (p : Paths (top σ).adj) :
      History F l 0 (top σ) p
  | next [Nonempty F] {V E : Type} [Fintype V] [Nonempty V] [Fintype E]
      {n : ℕ} {G : Network V E} {p : Paths G.adj} (prev : History F l n G p)
      (w : Lift (Rows E) F) (cap : (G.sub.sheet internal w).capped Prod.fst l)
      (ex : ∀ e, internal e → Matching.expands (perm internal w e))
      (d : Paths (G.sub.sheet internal w).adj) : History F l (n+1) (G.sub.sheet internal w) d

variable {G : Network V E} {p : Paths G.adj}
omit [Nonempty F] in
theorem History.properties (h : History F l n G p) : G.Regular ∧ G.localSparse l := by
  induction h with
  | root σ _ sp _ => exact ⟨topRegular σ,sp⟩
  | @next _ V E _ _ _ n G p prev w cap ex d ih =>
    exact ⟨G.sub.sheetReg internal w (G.bundledReg ih.1),cappedSmall _ _ cap⟩

structure Sequence (F : Type) [Fintype F] (l n : ℕ) where
  V : Type
  E : Type
  [fv : Fintype V]
  [nv : Nonempty V]
  [fe : Fintype E]
  G : Network V E
  p : Paths G.adj
  history : History F l n G p
attribute [instance] Sequence.fv Sequence.nv Sequence.fe

theorem sequenceExists (size : Fintype.card F = 2^l) (hl : 10000 ≤ l) (n : ℕ) :
    Nonempty (Sequence F l n) := by
  have load : UniformLoad F l := fun B h => B.load l h hl size
  induction n with
  | zero =>
    obtain ⟨σ,ex,sp⟩ := chooseTop size load
    let Y := top σ
    have conn : linked Y.adj := Y.bundleReach σ ex size id (fun e => Y.link e)
    let p := shortest Y.flip conn
    exact ⟨⟨_,_,Y,p,.root σ ex sp p⟩⟩
  | succ n ih =>
    obtain ⟨R⟩ := ih
    have reg := R.history.properties.1
    obtain ⟨w,cap,ex⟩ := R.G.sub.chooseSheet internal size load (R.G.bundledReg reg)
    have conn := R.G.sub.connected internal w (R.G.subConnected R.p) (R.G.coverSub reg) size ex
    let d := shortest (R.G.sub.sheet internal w).flip conn
    exact ⟨⟨_,_,_,d,.next R.history w cap ex d⟩⟩

structure AtScale (d : Distance V) (F : Type) (l j : ℕ) where
  Ω : Type
  [fo : Fintype Ω]
  sample : (F ⊕ F → V) → Partition (F ⊕ F) Ω
  diam : ∀ f w x y, (sample f).part w x = (sample f).part w y →
    d.D (f x) (f y) ≤ 4010 * (width:ℝ)^j * l - 500*l
  sep : ∀ f x y, ((width:ℝ)^j * l) * (sample f).sep x y ≤ 40960 * d.D (f x) (f y)
attribute [instance] AtScale.fo

def AtScale.raiseLevel {d : Distance V} {e : Distance U} (hl : 4 ≤ l)
    (C : Chart e d l width) (P : AtScale d F l j) : AtScale e F l (j+1) where
  Ω := Fin width × P.Ω
  sample f := {law := pairLaw C.rounding.p fun w => (P.sample (C.image w ∘ f)).law
               part w := (P.sample (C.image w.1 ∘ f)).part w.2}
  diam f w x y h := by
    have a := P.diam (C.image w.1 ∘ f) w.2 x y h
    simp only [Function.comp_apply] at a
    have b : (4:ℝ) ≤ width := by exact_mod_cast long
    have c : (4:ℝ) ≤ l := by exact_mod_cast hl
    have u := C.rounding.back w.1 (f x) (f y)
    change e.D (f x) (f y) ≤ width * d.D (C.image w.1 (f x)) (C.image w.1 (f y)) + _ at u
    rw [pow_succ]
    nlinarith only [u,mul_le_mul_of_nonneg_left a (by positivity : (0:ℝ) ≤ width),
      mul_nonneg (sub_nonneg.mpr b) (Nat.cast_nonneg (α := ℝ) l),
      mul_nonneg (sub_nonneg.mpr c) (Nat.cast_nonneg (α := ℝ) width),b,c]
  sep f x y := by
    simp only [Partition.sep,pairAvg,pow_succ]
    have h := C.rounding.p.mono fun w => P.sep (C.image w ∘ f) x y
    rw [Law.mul,Law.mul] at h
    have c := C.rounding.contraction (f x) (f y)
    unfold Partition.sep at h
    simp only [Function.comp_apply,Chart.rounding] at h c ⊢
    linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) width),c]

omit [Nonempty F] in
theorem History.scales (h : History F l n G p) (size : Fintype.card F = 2^l)
    (hl : 1310720000000 ≤ l) (j : ℕ) (hj : j < n) : Nonempty (AtScale p.dist F l j) := by
  induction h generalizing j with
  | root => omega
  | @next _ V E _ _ _ n G p prev w cap ex d ih =>
    obtain ⟨reg,sp⟩ := prev.properties
    let r := shortest G.sub.flip (G.subConnected p)
    have back := G.sub.sheetBack internal w (G.coverSub reg) size (by omega) ex d r
    cases j with
    | zero =>
      let Y := G.sub.sheet internal w
      have down (x y : Child V E F) : r.len x.1 y.1 ≤ d.len x y :=
        r.least _ _ _ ((d.path x y).send Prod.fst (G.sub.projects internal w))
      obtain ⟨one⟩ := Y.level G.sub d r Prod.fst l hl size
        (G.sub.sheetReg internal w (G.bundledReg reg)) (G.subReg reg) cap (G.subSparse sp) down back
      refine ⟨⟨one.Ω,one.sets,?_,?_⟩⟩
      · intro f w x y hx
        rw [pow_zero]
        linarith [one.sd f w x y hx,Nat.cast_nonneg (α := ℝ) l]
      · simpa only [pow_zero,one_mul] using one.ss
    | succ j =>
      obtain ⟨P⟩ := ih j (by omega)
      exact ⟨P.raiseLevel (by omega) (G.chart w p r d back)⟩

def AtScale.sets {d : Distance V} (P : AtScale d F l j) : SmallSets d (F ⊕ F) P.Ω ((width:ℝ)^j*l) :=
  ⟨P.sample,fun f w x y h => (P.diam f w x y h).trans (by linarith [Nat.cast_nonneg (α := ℝ) l]),P.sep⟩

structure OnSubset (d : Distance V) (S : Finset V) (s : ℝ) where
  Ω : Type
  [fo : Fintype Ω]
  P : Partition S Ω
  diam : ∀ w x y, P.part w x = P.part w y → d.D x.val y.val ≤ ((4010 : ℕ) : ℝ)*s
  sep : ∀ x y, s * P.sep x y ≤ ((40960 : ℕ) : ℝ) * d.D x.val y.val

omit [Width] [Nonempty F] [Fintype V] in
theorem restrictSets {d : Distance V} {Ω : Type} [Fintype Ω] {s : ℝ}
    (P : SmallSets d (F ⊕ F) Ω s) (S : Finset V) (hs : S.card ≤ 2*Fintype.card F) :
    Nonempty (OnSubset d S s) := by
  have le : Fintype.card S ≤ Fintype.card (F ⊕ F) := by
    rw [Fintype.card_coe,Fintype.card_sum,← two_mul];exact hs
  obtain ⟨i⟩ := Function.Embedding.nonempty_of_card_le le
  let f := Function.extend i (fun x : S => x.val) (fun _ => Classical.arbitrary V)
  have eq (x : S) : f (i x) = x.val := i.injective.extend_apply _ _ _
  let A := P.sample f
  let Q : Partition S Ω := ⟨A.law,fun w => name (A.part w ∘ i)⟩
  refine ⟨⟨Ω,Q,?_,?_⟩⟩
  · intro w x y h
    have he := (sameName (A.part w ∘ i) x y).mp h
    rw [show ((4010 : ℕ) : ℝ) = 4010 by norm_num]
    simpa only [eq] using P.diameter f w (i x) (i y) he
  · intro x y
    have e : Q.sep x y = A.sep (i x) (i y) := by
      simp only [Q,Partition.sep,ne_eq,sameName,Function.comp_apply]
    rw [e]
    rw [show ((40960 : ℕ) : ℝ) = 40960 by norm_num]
    simpa only [eq] using P.separate f (i x) (i y)

omit [Nonempty F] in
theorem sets (h : History F l n G p) (size : Fintype.card F = 2^l)
    (hl : 1310720000000 ≤ l) (j : ℕ) (hj : j < n) (S : Finset V)
    (hs : S.card ≤ 2*2^l) : Nonempty (OnSubset p.dist S ((width:ℝ)^j*l)) :=
  restrictSets (h.scales size hl j hj).some.sets S (by rw [size];exact hs)
end Network
end Gap
