module
public import Gap.Realization
public import Gap.Prescriptions
@[expose] public section
noncomputable section
namespace Gap
open Finset
open scoped Classical
variable {I J : Type}

theorem sumCover (s : Finset I) (w : I → ℝ) (pos : ∀ i, 0 ≤ w i)
    (t : Finset J) (P : J → I → Prop) (cover : ∀ i ∈ s, ∃ j ∈ t, P j i)
    (b : J → ℝ) (bound : ∀ j ∈ t, ∑ i ∈ s.filter (P j), w i ≤ b j) :
    ∑ i ∈ s, w i ≤ ∑ j ∈ t, b j := by
  apply le_trans _ (sum_le_sum bound)
  simp only [sum_filter]
  rw [sum_comm (s := t)]
  apply sum_le_sum
  intro i hi
  obtain ⟨j,hj,h⟩ := cover i hi
  exact (ite_eq_left h (t := w i) (e := (0:ℝ))).symm.le.trans
    (single_le_sum (f := fun j => if P j i then w i else 0)
      (fun _ _ => by split; exact pos _;exact le_rfl) hj)

namespace Base
variable {V E F : Type} (B : Base V E)
abbrev Atom (E F : Type) := (E × F) × F
abbrev Port (V E F : Type) := (V × F) × E
abbrev Trace (E F : Type) := Finset (Atom E F)

def left (i : Atom E F) := B.first i.1
def right (i : Atom E F) := (B.dst i.1.1,i.2)
def ends (R : Trace E F) := R.image B.left ∪ R.image B.right
def active (t : Port V E F) (i : Atom E F) :=
  i.1.1 = t.2 ∧ (B.left i = t.1 ∨ B.right i = t.1)
def side (t : Port V E F) := if B.src t.2 = t.1.1 then B.dst t.2 else B.src t.2
def point (t : Port V E F) (u : F) := (B.side t,u)
def trial (t : Port V E F) (u : F) : Atom E F :=
  if B.src t.2 = t.1.1 then ((t.2,t.1.2),u) else ((t.2,u),t.1.2)

theorem trialEnds (t : Port V E F) (a : Atom E F) (u : F)
    (h : B.trial t u = a) (inc : B.src t.2 = t.1.1 ∨ B.dst t.2 = t.1.1) :
    (B.left a = t.1 ∧ B.right a = B.point t u) ∨
    (B.right a = t.1 ∧ B.left a = B.point t u) := by
  subst a
  by_cases he : B.src t.2 = t.1.1
  · left; simp [trial,left,right,first,point,side,he]
  · right; simp [trial,left,right,first,point,side,he,inc.resolve_left he]

variable [Fintype E]
theorem trialAll (ok : B.Admissible) (t : Port V E F) (i : Atom E F) (h : B.active t i) :
    ∃ u, B.trial t u = i := by
  rcases t with ⟨⟨v,x⟩,e⟩
  rcases i with ⟨⟨b,y⟩,z⟩
  change b = e ∧ ((B.src b,y) = (v,x) ∨ (B.dst b,z) = (v,x)) at h
  obtain ⟨rfl,h|h⟩ := h
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact ⟨z,by simp [trial]⟩
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact ⟨y,by simp [trial,ok.loopless]⟩

def ports (v : V × F) : Finset (Port V E F) :=
  (univ.filter fun i => B.src i = v.1 ∨ B.dst i = v.1).image fun i => (v,i)

theorem portCard (ok : B.Admissible) (v : V × F) : (B.ports v).card ≤ 200 :=
  card_image_le.trans (ok.degree _)

theorem hasPort (v : V × F) (i : Atom E F) (h : B.left i = v ∨ B.right i = v) :
    ∃ t ∈ B.ports v, B.active t i := by
  refine ⟨(v,i.1.1),mem_image.mpr ⟨_,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩,rfl,h⟩
  rcases h with h|h
  · exact Or.inl (Prod.mk.inj h).1
  · exact Or.inr (Prod.mk.inj h).1

omit [Fintype E] in
theorem endpoint {R : Trace E F} {i : Atom E F} (hi : i ∈ R) :
    B.left i ∈ B.ends R ∧ B.right i ∈ B.ends R :=
  ⟨mem_union_left _ (mem_image_of_mem _ hi),mem_union_right _ (mem_image_of_mem _ hi)⟩

omit [Fintype E] in
theorem endsMono {R Q : Trace E F} (h : R ⊆ Q) : B.ends R ⊆ B.ends Q :=
  union_subset_union (image_mono _ h) (image_mono _ h)

def closedOn (R : Trace E F) (U : Finset (V × F)) :=
  ∀ i ∈ R, B.left i ∈ U ↔ B.right i ∈ U

structure Scan (S : Finset (V × F)) (T : Finset (Port V E F)) (R : Trace E F) : Prop where
  closed : ∀ U, S ⊆ U → B.closedOn R U → B.ends R ⊆ U
  waiting : ∀ i ∈ R, B.left i ∈ S ∨ B.right i ∈ S → ∃ t ∈ T, B.active t i

def valid (S : Finset (V × F)) (T : Finset (Port V E F)) :=
  ∀ t ∈ T, t.1 ∈ S ∧ (B.src t.2 = t.1.1 ∨ B.dst t.2 = t.1.1)

variable {B} {S : Finset (V × F)} {T : Finset (Port V E F)} {R : Trace E F}
  {t : Port V E F} {i : Atom E F} {u : F}

theorem startValid (B : Base V E) (v : V × F) : B.valid {v} (B.ports v) := by
  intro t ht
  obtain ⟨b,hb,rfl⟩ := mem_image.mp ht
  exact ⟨mem_singleton_self _,(mem_filter.mp hb).2⟩

omit [Fintype E] in
theorem Scan.done (a : B.Scan S ∅ R) : R = ∅ := by
  have h (i : Atom E F) (hi : i ∈ R) : ¬ (B.left i ∈ S ∨ B.right i ∈ S) := by
    intro h
    obtain ⟨t,ht,_⟩ := a.waiting i hi h
    exact notMem_empty _ ht
  have sub := a.closed S Subset.rfl fun i hi => by
    have := h i hi
    tauto
  exact eq_empty_iff_forall_notMem.mpr fun i hi => h i hi (Or.inl (sub (B.endpoint hi).1))

omit [Fintype E] in
theorem Scan.skip (a : B.Scan S T R) (h : ¬ ∃ i ∈ R, B.active t i) : B.Scan S (T.erase t) R := by
  refine ⟨a.closed,?_⟩
  intro i hi he
  obtain ⟨s,hs,b⟩ := a.waiting _ hi he
  exact ⟨s,mem_erase.mpr ⟨by rintro rfl;exact h ⟨_,hi,b⟩,hs⟩,b⟩

def extra (B : Base V E) (S : Finset (V × F)) (v : V × F) :=
  if v ∈ S then ∅ else B.ports v

theorem nextValid (h : B.valid S T) (v : V × F) : B.valid (insert v S) (T ∪ B.extra S v) := by
  intro t ht
  rcases mem_union.mp ht with ht|ht
  · exact ⟨mem_insert_of_mem (h _ ht).1,(h _ ht).2⟩
  unfold extra at ht
  split at ht
  · contradiction
  obtain ⟨b,hb,rfl⟩ := mem_image.mp ht
  exact ⟨mem_insert_self _ _,(mem_filter.mp hb).2⟩

theorem Scan.take (a : B.Scan S T R) (val : B.valid S T) (ht : t ∈ T)
    (he : B.trial t u = i) :
    B.Scan (insert (B.point t u) S) (T ∪ B.extra S (B.point t u)) (R.erase i) := by
  have ep := B.trialEnds _ _ _ he (val t ht).2
  refine ⟨?_,?_⟩
  · intro W hw cl
    apply (B.endsMono (erase_subset i R)).trans
    apply a.closed W ((subset_insert _ S).trans hw)
    intro j hj
    by_cases eq : j = i
    · subst j
      have ha := hw (mem_insert_self _ _)
      have hb := hw (mem_insert_of_mem (val t ht).1)
      rcases ep with ⟨e,f⟩|⟨e,f⟩ <;> rw [e,f] <;> simp [ha,hb]
    exact cl _ (mem_erase.mpr ⟨eq,hj⟩)
  · intro j hj h
    by_cases old : B.left j ∈ S ∨ B.right j ∈ S
    · obtain ⟨s,hs,b⟩ := a.waiting _ (mem_erase.mp hj).2 old
      exact ⟨s,mem_union_left _ hs,b⟩
    simp only [mem_insert] at h
    have eq : B.left j = B.point t u ∨ B.right j = B.point t u := by tauto
    have hn : B.point t u ∉ S := by
      rintro h0
      rcases eq with e|e
      · exact old (Or.inl (e.symm ▸ h0))
      · exact old (Or.inr (e.symm ▸ h0))
    obtain ⟨s,hs,b⟩ := B.hasPort _ j eq
    exact ⟨s,mem_union_right _ (by rw [extra,ite_eq_right hn];exact hs),b⟩

omit [Fintype E] in
theorem remainder (val : B.valid S T) (ht : t ∈ T) (hi : i ∈ R) (he : B.trial t u = i) :
    S ∪ B.ends R = insert (B.point t u) S ∪ B.ends (R.erase i) := by
  have ep := B.trialEnds _ _ _ he (val t ht).2
  have eq : B.ends R = insert (B.left i) (insert (B.right i) (B.ends (R.erase i))) := by
    conv_lhs => rw [← insert_erase hi]
    ext; simp only [ends,image_insert,mem_insert,mem_union];tauto
  rw [eq]
  ext z
  have hh := (val t ht).1
  rcases ep with ⟨e,f⟩|⟨e,f⟩ <;> rw [e,f] <;> simp only [mem_insert,mem_union] <;>
    by_cases hz : z = t.1
  all_goals first | subst z; tauto | tauto
end Base
end Gap
