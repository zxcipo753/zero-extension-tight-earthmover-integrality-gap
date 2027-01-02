module
public import Gap.Expansion

@[expose] public section
noncomputable section
namespace Gap
open Finset
open scoped Classical


def a : ℝ := 1 / 40960000000
def q : ℝ := 100 * 4013 * 40960000000
def fee : ℝ := a / (100 * q)

theorem aPos : 0 < a := by norm_num [a]
theorem feePos : 0 < fee := by norm_num [fee,a,q]

variable {V E T Ω : Type} [Fintype V] [Fintype E] [Fintype T] [Nonempty T] [Fintype Ω]

namespace Distance
variable (d : Distance T)
omit [Nonempty T] in
theorem flip {p r : Law T} {b : ℝ} (h : d.test p r b) : d.test r p b := by
  intro f hf
  rw [abs_sub_comm]
  exact h f hf

omit [Nonempty T] in
theorem centerDist (p r : Law T) (x y : T) {b : ℝ} (h : d.test p r b) :
    d.D x y ≤ (p.avg fun t => d.D t x) + (r.avg fun t => d.D t y) + b := by
  have h1 := p.lower (a := d.D x y) (f := fun t => d.D t x + d.D t y)
    (fun t => by rw [d.symm t x]; exact d.tri x t y)
  rw [Law.add] at h1
  linarith [(le_abs_self _).trans (h _ (d.radial y))]

end Distance

structure Partition (V Ω : Type) [Fintype Ω] where
  law : Law Ω
  part : Ω → V → V

def Partition.sep (P : Partition V Ω) (x y : V) :=
  P.law.avg fun w => bit (P.part w x ≠ P.part w y)

structure SmallSets (d : Distance T) (V Ω : Type) [Fintype Ω] (s : ℝ) where
  sample : (V → T) → Partition V Ω
  diameter : ∀ z w x y, (sample z).part w x = (sample z).part w y →
    d.D (z x) (z y) ≤ 4010 * s
  separate : ∀ z x y, s * (sample z).sep x y ≤ 40960 * d.D (z x) (z y)

namespace Bundle
variable (B : Bundle V E) (d : Distance T) (ν : V → Law T) (b : E → ℝ) {s : ℝ}

theorem bundle (hs : 0 < s) (P : SmallSets d V Ω s)
    (transport : ∀ i, d.test (ν (B.l i)) (ν (B.r i)) (b i))
    (budget : B.e.avg b ≤ a * s / 100)
    (large : 4011 * s < d.F (B.v.bind ν)) :
    B.v.avg (fun x => bit (d.F (ν x) ≤ 4 * a * s)) < 1/2 := by
  by_contra! many
  let f := fun x => d.F (ν x)
  have half : B.v.avg (fun x => bit (4 * a * s < f x)) ≤ 1/2 := by
    have h := B.v.upper (a := 1) (f := fun x =>
      bit (4*a*s < f x) + bit (d.F (ν x) ≤ 4*a*s)) (fun x => by
        unfold f bit
        split <;> split <;> linarith)
    rw [Law.add] at h
    linarith
  have hbd : B.boundary f ≤ B.e.avg b := by
    apply B.e.mono
    intro i
    exact abs_le.mpr ⟨by unfold f; linarith [d.spreadDiff (d.flip (transport i))],
      d.spreadDiff (transport i)⟩
  have ha := mul_pos aPos hs
  have fav : B.v.avg f ≤ 5*a*s := by linarith [B.above f _ half]
  choose z hz using fun x => d.center (ν x)
  let dist := fun i => d.D (z (B.l i)) (z (B.r i))
  have dav : B.e.avg dist ≤ 11*a*s := by
    have h := B.e.mono (f := dist) (g := fun i => f (B.l i) + f (B.r i) + b i)
      (fun i => by
        unfold dist f
        rw [hz,hz]
        exact d.centerDist _ _ _ _ (transport i))
    rw [Law.add,B.regular] at h
    linarith
  let R := P.sample z
  have few : R.law.avg (fun w => 100 * B.e.avg
      (fun i => bit (R.part w (B.l i) ≠ R.part w (B.r i)))) < 1 := by
    have h := B.e.mono fun i => P.separate z (B.l i) (B.r i)
    rw [Law.mul,Law.mul] at h
    change s * B.e.avg (fun i => R.sep (B.l i) (B.r i)) ≤ 40960 * B.e.avg dist at h
    rw [Law.mul,Law.commute]
    apply lt_of_mul_lt_mul_left _ hs.le
    unfold Partition.sep at h
    unfold a at dav
    linarith only [h,dav,hs]
  obtain ⟨w,hw⟩ := R.law.pick _ few
  obtain ⟨u,hu⟩ := B.giant (R.part w) hw
  obtain ⟨v,hv⟩ : ∃ v, R.part w v = u := by
    by_contra! h
    simp [bit,h] at hu
    linarith
  let g := fun x => d.D (z x) (z v)
  have close : B.v.avg (fun x => bit (4010*s < g x)) ≤ 1/2 := by
    have h := B.v.upper (a := 1) (f := fun x =>
      bit (4010*s < g x) + bit (R.part w x = u)) (fun x => by
        unfold bit
        split <;> split <;> try norm_num
        rename_i h1 h2
        exact (h1.not_ge (P.diameter z w x v (h2.trans hv.symm))).elim)
    rw [Law.add] at h
    linarith
  have gb : B.boundary g ≤ B.e.avg dist :=
    B.e.mono fun i => d.radial (z v) (z (B.l i)) (z (B.r i))
  have root := d.atCenter (B.v.bind ν) (z v)
  rw [Law.bind_avg] at root
  have h := B.v.mono (f := fun x => (ν x).avg (fun t => d.D t (z v)))
      (g := fun x => f x + g x) fun x => by
    unfold f g
    rw [hz]
    have hh := (ν x).mono fun t => d.tri t (z x) (z v)
    rwa [Law.add,Law.const] at hh
  rw [Law.add] at h
  unfold a at fav dav
  linarith only [large,root,h,fav,dav,gb,B.above g _ close,hs]

end Bundle
end Gap
