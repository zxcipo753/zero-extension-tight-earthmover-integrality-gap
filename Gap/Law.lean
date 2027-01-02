module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace Gap
open Finset

variable {T U : Type} [Fintype T] [Fintype U]

structure Law (T : Type) [Fintype T] where
  w : T → ℝ
  pos : ∀ x, 0 ≤ w x
  total : ∑ x, w x = 1

namespace Law
def avg (p : Law T) (f : T → ℝ) := ∑ x, p.w x * f x
variable (p : Law T) (f g : T → ℝ)

theorem mono {f g : T → ℝ} (h : ∀ x, f x ≤ g x) : p.avg f ≤ p.avg g :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (p.pos i)

@[simp] theorem const (a : ℝ) : p.avg (fun _ => a) = a := by
  rw [avg, ← sum_mul, p.total, one_mul]

theorem upper {f : T → ℝ} {a : ℝ} (h : ∀ x, f x ≤ a) : p.avg f ≤ a :=
  (p.mono h).trans_eq (p.const a)

theorem lower {f : T → ℝ} {a : ℝ} (h : ∀ x, a ≤ f x) : a ≤ p.avg f :=
  (p.const a).symm.trans_le (p.mono h)

theorem pick {a : ℝ} (h : p.avg f < a) : ∃ x, f x < a := by
  by_contra! hn
  exact h.not_ge (p.lower hn)

theorem add : p.avg (fun x => f x + g x) = p.avg f + p.avg g := by
  simp [avg, mul_add, sum_add_distrib]

theorem sub : p.avg (fun x => f x - g x) = p.avg f - p.avg g := by
  simp [avg, mul_sub, sum_sub_distrib]

theorem mul (c : ℝ) : p.avg (fun x => c * f x) = c * p.avg f := by
  simp [avg, mul_sum, mul_left_comm c]

theorem div (c : ℝ) : p.avg (fun x => f x / c) = p.avg f / c := by
  simp [avg, mul_div_assoc, sum_div]

theorem commute (q : Law U) (k : T → U → ℝ) :
    p.avg (fun x => q.avg (k x)) = q.avg (fun y => p.avg fun x => k x y) := by
  simp only [avg, mul_sum]
  rw [sum_comm]
  simp only [mul_left_comm]

theorem sums (k : T → U → ℝ) :
    p.avg (fun x => ∑ y, k x y) = ∑ y, p.avg fun x => k x y := by
  unfold avg
  exact (sum_congr rfl fun _ _ => by rw [mul_sum]).trans sum_comm

theorem absAvg : |p.avg f| ≤ p.avg fun x => |f x| := by
  apply abs_le.mpr
  constructor
  · have h := p.mono (f := fun x => 0 - |f x|) (g := f) fun x => by
      rw [zero_sub]; exact neg_abs_le _
    rw [sub, const, zero_sub] at h
    exact h
  · exact p.mono fun _ => le_abs_self _

def bind (k : T → Law U) : Law U where
  w y := p.avg fun x => (k x).w y
  pos y := p.lower fun _ => Law.pos _ y
  total := by rw [← sums]; exact (congrArg p.avg (funext fun x => (k x).total)).trans (p.const 1)

@[simp] theorem bind_avg (k : T → Law U) (h : U → ℝ) :
    (p.bind k).avg h = p.avg fun x => (k x).avg h := by
  simp only [avg, bind, mul_sum, sum_mul, mul_assoc]
  rw [sum_comm]

def mid (q : Law T) : Law T where
  w x := (p.w x + q.w x) / 2
  pos x := by have := p.pos x; have := q.pos x; positivity
  total := by rw [← sum_div, sum_add_distrib, p.total, q.total]; norm_num

@[simp] theorem mid_avg (q : Law T) :
    (p.mid q).avg f = (p.avg f + q.avg f) / 2 := by
  simp [avg, mid, div_mul_eq_mul_div, add_mul, ← sum_div, sum_add_distrib]

open Classical in
def atom (t : T) : Law T where
  w x := if t = x then 1 else 0
  pos x := by split; exact zero_le_one; exact le_rfl
  total := by rw [Finset.sum_ite_eq, ite_eq_left (mem_univ t)]

@[simp] theorem atom_avg (t : T) : (atom t).avg f = f t := by
  classical
  simp [avg, atom]

def uniform (T : Type) [Fintype T] [Nonempty T] : Law T where
  w _ := 1 / Fintype.card T
  pos _ := by positivity
  total := by
    have h : (0 : ℝ) < Fintype.card T := by exact_mod_cast Fintype.card_pos
    rw [sum_const, card_univ, nsmul_eq_mul, mul_one_div, div_self h.ne']

end Law

structure Distance (T : Type) where
  D : T → T → ℝ
  refl : ∀ x, D x x = 0
  symm : ∀ x y, D x y = D y x
  tri : ∀ x y z, D x z ≤ D x y + D y z

namespace Distance
variable (d : Distance T)
omit [Fintype T] in
theorem pos (x y : T) : 0 ≤ d.D x y := by
  have h := d.tri x y x
  rw [d.refl, d.symm y x] at h
  linarith

def Lip (f : T → ℝ) := ∀ x y, |f x - f y| ≤ d.D x y
omit [Fintype T] in
theorem radial (z : T) : d.Lip (fun x => d.D x z) := by
  intro x y
  have h := d.tri y x z
  rw [d.symm y x] at h
  exact abs_le.mpr ⟨by linarith, by linarith [d.tri x y z]⟩

def test (p q : Law T) (r : ℝ) :=
  ∀ f, d.Lip f → |p.avg f - q.avg f| ≤ r

variable [Nonempty T]
def F (p : Law T) := univ.inf' univ_nonempty (fun z => p.avg fun x => d.D x z)
theorem center (p : Law T) : ∃ z, d.F p = p.avg fun x => d.D x z := by
  obtain ⟨z, _, h⟩ := exists_mem_eq_inf' univ_nonempty (fun z => p.avg fun x => d.D x z)
  exact ⟨z, h⟩
theorem atCenter (p : Law T) (z : T) : d.F p ≤ p.avg fun x => d.D x z :=
  inf'_le _ (mem_univ z)
theorem Fpos (p : Law T) : 0 ≤ d.F p := by
  obtain ⟨z,h⟩ := d.center p
  rw [h]
  exact p.lower fun x => d.pos x z

theorem spreadDiff {p q : Law T} {r : ℝ} (h : d.test p q r) : d.F p - d.F q ≤ r := by
  obtain ⟨z,hz⟩ := d.center q
  rw [hz]
  have hh := (le_abs_self _).trans (h _ (d.radial z))
  linarith [d.atCenter p z]

theorem midLower (p q : Law T) : (d.F p + d.F q)/2 ≤ d.F (p.mid q) := by
  obtain ⟨z,h⟩ := d.center (p.mid q)
  rw [h, Law.mid_avg]
  linarith [d.atCenter p z, d.atCenter q z]
end Distance
end Gap
