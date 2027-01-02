module
public import Gap.Intermediate

@[expose] public section
noncomputable section
namespace Gap
open Finset Sum
open scoped Classical

variable {T U X : Type} [Fintype T] [Fintype U] [Fintype X] {h : ℝ}

def sprouts (d : Distance T) (f : T → ℝ) (hf : ∀ x, 0 ≤ f x) : Distance T where
  D x y := if x = y then 0 else d.D x y + f x + f y
  refl x := by simp
  symm x y := by
    by_cases e : x = y
    · subst y; simp
    · rw [ite_eq_right e,ite_eq_right (Ne.symm e),d.symm]; ring
  tri x y z := by
    by_cases a : x = y
    · subst y; simp
    by_cases b : y = z
    · subst z; simp
    rw [ite_eq_right a,ite_eq_right b]
    split <;> linarith [hf x,hf y,hf z,d.pos x y,d.pos y z,d.tri x y z]

namespace Instance
variable (G : Instance X T) (hh : 0 ≤ h)

def raised : Instance X T where
  d := sprouts G.d (fun _ => h/2) (fun _ => div_nonneg hh (by norm_num : (0:ℝ) ≤ 2))
  strict x y ne := by simp only [sprouts,ite_eq_right ne]; linarith [G.strict x y ne]
  edges := G.edges
  pins := G.pins
  L := G.L
  length := G.length

theorem raisedD (x y : T) : (G.raised hh).d.D x y = surcharge G.d h x y := by
  by_cases ne : x = y
  · subst y; simp [surcharge,Distance.refl]
  simp only [raised,sprouts,surcharge,ite_eq_right ne]; ring

theorem raisedP [Nonempty T] : (G.raised hh).P ≤ G.P + h/2/G.L := by
  inhabit T
  apply sub_le_iff_le_add.mp
  refine le_csInf (s := Set.range G.metric) ⟨_,G.extensionOf (fun _ => Law.atom default),rfl⟩ ?_
  rintro _ ⟨m,rfl⟩
  let f := Sum.elim (fun _ : X => (0:ℝ)) (fun _ : T => h/2)
  let m' := sprouts m.val f (fun x => by cases x <;> simp [f,div_nonneg hh (by norm_num : (0:ℝ) ≤ 2)])
  let n : (G.raised hh).feasible := ⟨m',fun x y => by simp [m',sprouts,f,m.property,raised]⟩
  have bound : (G.raised hh).P ≤ (G.raised hh).metric n := csInf_le
    (s := Set.range (G.raised hh).metric)
    ⟨0,by rintro _ ⟨v,rfl⟩; exact (G.raised hh).metricPos v⟩ ⟨n,rfl⟩
  apply sub_le_iff_le_add.mpr
  apply bound.trans
  have eq (x y : X) : m'.D (inl x) (inl y) = m.val.D (inl x) (inl y) := by
    by_cases e : x = y
    · subst y; simp [Distance.refl]
    simp [m',sprouts,f,e]
  have pin (x : X) (t : T) : m'.D (inl x) (inr t) = m.val.D (inl x) (inr t) + h/2 := by
    simp [m',sprouts,f]
  change G.edges.avg (fun z => m'.D (inl z.1) (inl z.2)) +
    G.pins.avg (fun z => m'.D (inl z.1) (inr z.2)) / G.L ≤ _
  simp only [eq,pin,Law.add,Law.const,metric,add_div,add_assoc,le_refl]

theorem raisedI [Nonempty T] : G.I ≤ (G.raised hh).I := by
  inhabit T
  refine le_csInf (s := Set.range (G.raised hh).integral) ⟨_,fun _ => default,rfl⟩ ?_
  rintro _ ⟨f,rfl⟩
  have bd : G.I ≤ G.integral f := csInf_le (s := Set.range G.integral)
    ⟨0,by
      rintro _ ⟨g,rfl⟩
      exact add_nonneg (G.edges.lower fun _ => G.d.pos _ _)
        (div_nonneg (G.pins.lower fun _ => G.d.pos _ _) G.length.le)⟩ ⟨f,rfl⟩
  have mono (x y) : G.d.D x y ≤ (G.raised hh).d.D x y := by
    rw [G.raisedD,surcharge]; split <;> linarith
  exact bd.trans (add_le_add (G.edges.mono fun _ => mono _ _)
    (div_le_div_of_nonneg_right (G.pins.mono fun _ => mono _ _) G.length.le))

theorem paddedEarth [Nonempty T] (t : T) (U : Type) [Fintype U] :
    ((G.pad t U).raised hh).E ≤ (G.raised hh).E := by
  let H := (G.pad t U).raised hh
  have iso (x y) : H.d.D (inl x) (inl y) = (G.raised hh).d.D x y := by
    by_cases ne : x = y
    · subst y; simp [Distance.refl]
    simp [H,raisedD,surcharge,pad,extend,leaves,stem,collapse,ne]
  refine le_csInf (s := Set.range (G.raised hh).earth) ⟨_,fun _ => Law.atom t,rfl⟩ ?_
  rintro _ ⟨μ,rfl⟩
  apply (H.upper (fun x => push inl (μ x))).trans
  change G.edges.avg _ + (G.pins.bind _).avg _ / G.L ≤ _
  rw [Law.bind_avg]
  simp only [Law.atom_avg]
  refine add_le_add (G.edges.mono fun _ => pushPrice inl _ _ iso _ _)
    (div_le_div_of_nonneg_right (G.pins.mono ?_) G.length.le)
  intro z
  have b := pushPrice inl _ _ iso (μ z.1) (Law.atom z.2)
  rw [pushAtom] at b
  exact b
end Instance
end Gap
