module
public import Gap.Bundle
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

@[expose] public section
noncomputable section
namespace Gap
open Finset
open scoped Classical


variable {T X : Type} [Fintype T]

/-- A primal earthmover witness. Marginals are tested on all functions. -/
structure Plan (p r : Law T) where
  joint : Law (T × T)
  fst : ∀ f, joint.avg (fun xy => f xy.1) = p.avg f
  snd : ∀ f, joint.avg (fun xy => f xy.2) = r.avg f

namespace Plan
variable {p r : Law T}
def price (π : Plan p r) (d : Distance T) := π.joint.avg fun xy => d.D xy.1 xy.2

theorem test (π : Plan p r) (d : Distance T) : d.test p r (π.price d) := by
  intro f hf
  rw [← π.fst,← π.snd,← Law.sub]
  exact (π.joint.absAvg _).trans (π.joint.mono fun xy => hf _ _)

def atoms (x y : T) : Plan (Law.atom x) (Law.atom y) where
  joint := Law.atom (x,y)
  fst f := by simp
  snd f := by simp

def coupled {I : Type} [Fintype I] (w : Law I) (f g : I → T)
    (h : ∀ k, w.avg (fun i => k (f i)) = p.avg k)
    (h' : ∀ k, w.avg (fun i => k (g i)) = r.avg k) : Plan p r where
  joint := w.bind fun i => Law.atom (f i,g i)
  fst k := by simpa using h k
  snd k := by simpa using h' k

def independent (p r : Law T) : Plan p r where
  joint := p.bind fun x => r.bind fun y => Law.atom (x,y)
  fst k := by simp
  snd k := by simp

def W (d : Distance T) (p r : Law T) := sInf (Set.range fun π : Plan p r => π.price d)
theorem bound (d : Distance T) (π : Plan p r) : W d p r ≤ π.price d :=
  csInf_le (s := Set.range fun π : Plan p r => π.price d) ⟨(0 : ℝ),by rintro _ ⟨ρ,rfl⟩;exact ρ.joint.lower fun _ => d.pos _ _⟩ ⟨π,rfl⟩

/-- A dual pseudometric suffices for comparison with the metric LP. -/
def values (d : Distance T) (p r : Law T) :=
  {b : ℝ | ∃ f, d.Lip f ∧ b = |p.avg f - r.avg f|}

theorem inhabited (d : Distance T) (p r : Law T) : (values d p r).Nonempty :=
  ⟨_,fun _ => 0,fun x y => by simpa using d.pos x y,rfl⟩

theorem bounded (d : Distance T) (p r : Law T) : BddAbove (values d p r) := by
  refine ⟨(independent p r).price d,?_⟩
  rintro _ ⟨f,hf,rfl⟩
  exact (independent p r).test d f hf

def dual (d : Distance T) : Distance (Law T) where
  D p r := sSup (values d p r)
  refl p := by
    apply le_antisymm
    · apply csSup_le (inhabited _ _ _)
      rintro _ ⟨f,_,rfl⟩
      simp
    · obtain ⟨_,f,hf,rfl⟩ := inhabited d p p
      exact (abs_nonneg _).trans (le_csSup (bounded _ _ _) ⟨f,hf,rfl⟩)
  symm p r := by
    have e : values d p r = values d r p := by
      ext b
      simp only [values,Set.mem_ofPred_eq]
      simp_rw [abs_sub_comm (p.avg _) (r.avg _)]
    rw [e]
  tri p r t := by
    apply csSup_le (inhabited _ _ _)
    rintro _ ⟨f,hf,rfl⟩
    exact (abs_sub_le _ (r.avg f) _).trans (add_le_add
      (le_csSup (bounded _ _ _) ⟨f,hf,rfl⟩) (le_csSup (bounded _ _ _) ⟨f,hf,rfl⟩))

theorem dual_le (d : Distance T) (p r : Law T) : (dual d).D p r ≤ W d p r := by
  unfold W
  refine le_csInf ?_ ?_
  · exact ⟨_,independent p r,rfl⟩
  rintro _ ⟨π,rfl⟩
  apply csSup_le (inhabited _ _ _)
  rintro _ ⟨f,hf,rfl⟩
  exact π.test d f hf

theorem onAtoms (d : Distance T) (x y : T) :
    (dual d).D (Law.atom x) (Law.atom y) = d.D x y := by
  apply le_antisymm
  · refine (dual_le _ _ _).trans ((bound d (atoms x y)).trans ?_)
    simp [price,atoms]
  · have h := le_csSup (bounded d (Law.atom x) (Law.atom y))
      (show |(Law.atom x).avg (fun t => d.D t y) - (Law.atom y).avg (fun t => d.D t y)| ∈
        values d (Law.atom x) (Law.atom y) from ⟨_,d.radial y,rfl⟩)
    simp only [Law.atom_avg,d.refl,sub_zero,abs_of_nonneg (d.pos x y)] at h
    exact h

theorem W_atoms (d : Distance T) (x y : T) :
    W d (Law.atom x) (Law.atom y) = d.D x y := by
  apply le_antisymm
  · exact (bound d (atoms x y)).trans (by simp [price,atoms])
  · exact (onAtoms d x y).symm.trans_le (dual_le _ _ _)
end Plan
end Gap
