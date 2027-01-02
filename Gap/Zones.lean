module
public import Gap.Region
public import Gap.Construction

@[expose] public section
noncomputable section
namespace Gap
open Finset
open scoped Classical

variable {V T Ω Z F : Type} [Fintype V] [Fintype T] [Fintype Ω] [Fintype Z]

structure Zones (D : V → V → ℝ) (l m : ℕ) where
  u : V → ℕ
  lip : ∀ x y, (u x : ℝ) ≤ u y + D x y
  near : Region D l (1000*l) (fun x y => D x y ≤ m ∧ u x ≤ 2*m ∧ u y ≤ 2*m)
  far : Region D l (1000*l) (fun x y => D x y ≤ m ∧ m < u x ∧ m < u y)

theorem Zones.partition {D : V → V → ℝ} {l m : ℕ} (R : Zones D l m)
    [NeZero l] [NeZero m] (hm : l ≤ 4096*m)
    (refl : ∀ x, D x x = 0) (sym : ∀ x y, D x y = D y x) (nn : ∀ x y, 0 ≤ D x y) :
    ∃ P : Partition V (Fin m × (V → V) × (V → V)),
      (∀ w x y, P.part w x = P.part w y → D x y ≤ 1002*l) ∧
      ∀ x y, l * P.sep x y ≤ 40960 * D x y := by
  have hl : (0:ℝ) < l := by exact_mod_cast NeZero.pos l
  have pm : (0:ℝ) < m := by exact_mod_cast NeZero.pos m
  have cm : (l:ℝ) ≤ 4096*m := by exact_mod_cast hm
  obtain ⟨A,da,sa⟩ := R.near.partition hl (by positivity) refl l
  obtain ⟨B,db,sb⟩ := R.far.partition hl (by positivity) refl l
  let p := Law.uniform (Fin m)
  let P := paste p (nearAt R.u) A B
  refine ⟨P,?_,?_⟩
  · intro w x y h
    simp only [P,paste,sameName,Prod.mk.injEq] at h
    obtain ⟨he,h⟩ := h
    rw [he] at h
    cases hy : nearAt R.u w.1 y
    · simp only [hy,Bool.false_eq_true,ite_false] at h
      linarith [db _ _ _ h]
    · simp only [hy,ite_true] at h
      linarith [da _ _ _ h]
  · intro x y
    have hd := nn x y
    by_cases small : D x y ≤ m
    · have hy := R.lip y x
      rw [sym y] at hy
      let c := 4096/((l:ℝ)+4096)+1/(l:ℝ)
      have bound : P.sep x y ≤ D x y / m + c * D x y := by
        apply pasteBound p (nearAt R.u) A B x y _ _ (threshold R.u x y (R.lip x y) hy)
        · intro w hx hy'
          simp [nearAt] at hx hy'
          exact sa x y ⟨small,by omega,by omega⟩
        · intro w hx hy'
          simp [nearAt] at hx hy'
          exact sb x y ⟨small,by omega,by omega⟩
        · unfold c;positivity
      have a1 : l * (D x y / m) ≤ 4096 * D x y := by
        rw [← mul_div_assoc,div_le_iff₀ pm]
        linarith only [mul_le_mul_of_nonneg_right cm hd]
      have a2 : (l:ℝ)*c ≤ 4097 := by
        unfold c
        field_simp
        linarith
      linarith only [a1,hd,mul_le_mul_of_nonneg_left bound hl.le,mul_le_mul_of_nonneg_right a2 hd]
    · linarith [mul_le_mul_of_nonneg_left (P.trivialBound x y) hl.le]

def ballPairs (d : Distance T) (r : ℝ) (z x y : T) :=
  d.D x z ≤ 32*r+3 ∧ d.D y z ≤ 32*r+3 ∧ d.D x y ≤ 32*r+3

theorem localBall (d : Distance T) (z : T) {l m : ℕ} [NeZero l] [NeZero m]
    (lower : a*l ≤ 32*m) (upper : 16*(m:ℝ) ≤ a*l)
    (R : Region d.D l 0 (ballPairs d (a*l) z)) :
    ∃ P : Partition T (T → T),
      (∀ w x y, P.part w x = P.part w y → d.D x y ≤ a*l/8) ∧
      ∀ x y, d.D x z ≤ 32*(a*l)+3 → d.D y z ≤ 32*(a*l)+3 →
        (a*l) * P.sep x y ≤ 40960 * d.D x y := by
  have hl : (0:ℝ) < l := by exact_mod_cast NeZero.pos l
  have ha := mul_pos aPos hl
  obtain ⟨P,hp,hs⟩ := R.partition hl le_rfl d.refl m
  refine ⟨P,fun w x y h => (hp w x y h).trans (by linarith),?_⟩
  intro x y hx hy
  by_cases small : d.D x y ≤ 32*(a*l)+3
  · have h := hs x y ⟨hx,hy,small⟩
    have h1 : (a*l) * (4096/((l:ℝ)+4096)) ≤ 4096 := by
      unfold a
      field_simp
      linarith
    have h2 : (a*l) * (1/(m:ℝ)) ≤ 32 := by
      rw [← mul_div_assoc,mul_one,div_le_iff₀ (by exact_mod_cast NeZero.pos m)]
      exact lower
    have h3 := d.pos x y
    linarith only [mul_le_mul_of_nonneg_left h ha.le,mul_le_mul_of_nonneg_right h1 h3,
      mul_le_mul_of_nonneg_right h2 h3,h3]
  · linarith [mul_le_mul_of_nonneg_left (P.trivialBound x y) ha.le]

def Partition.widen (P : Partition V Ω) (p : Law Z) : Partition V (Ω × Z) :=
  ⟨pairLaw P.law (fun _ => p),fun w => P.part w.1⟩

def Partition.widenLeft (P : Partition V Ω) (p : Law Z) : Partition V (Z × Ω) :=
  ⟨pairLaw p (fun _ => P.law),fun w => P.part w.2⟩

omit [Fintype T] in
theorem zipLevel [Nonempty Ω] [Nonempty Z] (d : Distance T) (l : ℕ)
    (P : (F ⊕ F → T) → Partition (F ⊕ F) Ω)
    (hp : ∀ f, (∀ w x y, (P f).part w x = (P f).part w y → d.D (f x) (f y) ≤ 1002*l) ∧
      ∀ x y, l * (P f).sep x y ≤ 40960 * d.D (f x) (f y))
    (B : T → Partition T Z)
    (hb : ∀ z, (∀ w x y, (B z).part w x = (B z).part w y → d.D x y ≤ a*l/8) ∧
      ∀ x y, d.D x z ≤ 32*(a*l)+3 → d.D y z ≤ 32*(a*l)+3 →
        (a*l) * (B z).sep x y ≤ 40960 * d.D x y) :
    Nonempty (OneLevel d F l) := by
  let u := Law.uniform Ω
  let v := Law.uniform Z
  refine ⟨{ Ω := Ω × Z
            sets := fun f => (P f).widen v
            sd := fun f w x y h => (hp f).1 w.1 x y h
            ss := ?_
            balls := fun z => (B z).widenLeft u
            bd := fun z w x y _ _ h => (hb z).1 w.2 x y h
            bs := ?_ }⟩
  · intro f x y
    simpa only [Partition.sep,Partition.widen,pairAvg,Law.const] using (hp f).2 x y
  · intro z x y hx hy
    simpa only [Partition.sep,Partition.widenLeft,pairAvg,Law.const] using (hb z).2 x y hx hy

abbrev outcomes (V : Type) [Fintype V] (m : ℕ) :
    Fintype (Fin m × (V → V) × (V → V)) := inferInstance

variable [Fintype F]

theorem combineLevel (d : Distance T) (l m k : ℕ) [NeZero l] [NeZero m] [NeZero k]
    (hm : l ≤ 4096*m) (lo : a*l ≤ 32*k) (hi : 16*(k:ℝ) ≤ a*l)
    (zones : ∀ f : F ⊕ F → T, Nonempty (Zones (fun x y => d.D (f x) (f y)) l m))
    (balls : ∀ z, Nonempty (Region d.D l 0 (ballPairs d (a*l) z))) :
    Nonempty (OneLevel d F l) := by
  choose P hp using fun f => (zones f).some.partition hm
    (fun _ => d.refl _) (fun _ _ => d.symm _ _) (fun _ _ => d.pos _ _)
  choose B hb using fun z => localBall d z lo hi (balls z).some
  refine @zipLevel T (Fin m × (F ⊕ F → F ⊕ F) × (F ⊕ F → F ⊕ F)) (T → T) F
    (outcomes (F ⊕ F) m) inferInstance ?_ ?_ d l P hp B hb
  · exact ⟨((⟨0,NeZero.pos m⟩ : Fin m), id, id)⟩
  · exact ⟨id⟩

theorem floorBounds (l c : ℕ) (hc : 0 < c) (h : 2*c ≤ l) :
    0 < l/c ∧ c*(l/c) ≤ l ∧ l ≤ (2*c)*(l/c) := by
  have h1 := Nat.div_add_mod l c
  have h2 := Nat.mod_lt l hc
  rw [mul_assoc]
  exact ⟨Nat.div_pos (by omega) hc,by omega,by omega⟩

theorem oneLevel (d : Distance T) (l : ℕ) (hl : 1310720000000 ≤ l)
    (zones : ∀ f : F ⊕ F → T, Nonempty (Zones (fun x y => d.D (f x) (f y)) l (l/2048)))
    (balls : ∀ z, Nonempty (Region d.D l 0 (ballPairs d (a*l) z))) :
    Nonempty (OneLevel d F l) := by
  let m := l/2048
  let k := l/655360000000
  have hm := floorBounds l 2048 (by decide) (by omega)
  have hk := floorBounds l 655360000000 (by decide) hl
  have : NeZero l := ⟨by omega⟩
  have : NeZero m := ⟨hm.1.ne'⟩
  have : NeZero k := ⟨hk.1.ne'⟩
  have lo : a*l ≤ 32*k := by
    have h : (l:ℝ) ≤ 1310720000000*k := by exact_mod_cast (show l ≤ 1310720000000*k from hk.2.2)
    unfold a;linarith
  have hi : 16*(k:ℝ) ≤ a*l := by
    have h : 655360000000*(k:ℝ) ≤ l := by exact_mod_cast (show 655360000000*k ≤ l from hk.2.1)
    unfold a;linarith
  exact combineLevel d l m k hm.2.2 lo hi zones balls
end Gap
