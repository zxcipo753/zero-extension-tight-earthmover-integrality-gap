module
public import Gap.Mixture
public import Gap.Matching

@[expose] public section
noncomputable section
namespace Gap
open Finset
open scoped Classical

structure Network (V E : Type) where
  l : E → V
  r : E → V

namespace Network
variable {V E : Type} (G : Network V E) (d : Distance V)

def oriented (n : V → ℕ) (p : V → V) (x y : V) := n y = n x + 1 ∧ p y = x

def forest (s : Finset E) := ∀ z : V, ∃ (n : V → ℕ) (p : V → V),
  n z = 0 ∧ (∀ x, d.D x (p x) ≤ 1) ∧
  ∀ e ∈ s, oriented n p (G.l e) (G.r e) ∨ oriented n p (G.r e) (G.l e)

theorem empty : G.forest d ∅ := by
  intro z
  exact ⟨fun _ => 0,id,rfl,fun x => by simp [d.refl],by simp⟩

def closed (s : Finset E) (U : Finset V) := ∀ e ∈ s, G.l e ∈ U ↔ G.r e ∈ U

theorem graft (s : Finset E) (f : G.forest d s) (U : Finset V) (cl : G.closed s U)
    (z x y : V) (hz : z ∈ U) (hx : x ∈ U) (hy : y ∉ U) (dist : d.D x y ≤ 1) :
    ∃ (n : V → ℕ) (p : V → V), n z = 0 ∧ (∀ u, d.D u (p u) ≤ 1) ∧
    (∀ e ∈ s, oriented n p (G.l e) (G.r e) ∨ oriented n p (G.r e) (G.l e)) ∧
    oriented n p x y := by
  obtain ⟨a,b,az,db,ab⟩ := f z
  obtain ⟨c,g,cy,dg,cg⟩ := f y
  let n := fun u => if u ∈ U then a u else c u + (a x + 1)
  let p := fun u => if u ∈ U then b u else if u = y then x else g u
  have left (u v) (hu : u ∈ U) (hv : v ∈ U) (h : oriented a b u v) :
      oriented n p u v := by simpa [oriented,n,p,hu,hv] using h
  have right (u v) (hu : u ∉ U) (hv : v ∉ U) (h : oriented c g u v) :
      oriented n p u v := by
    have hne : v ≠ y := by intro e; have := h.1; subst v; omega
    unfold oriented n p
    simp only [ite_eq_right hu,ite_eq_right hv,ite_eq_right hne]
    exact ⟨by have := h.1; omega,h.2⟩
  refine ⟨n,p,by simp [n,hz,az],?_,?_,by simp [oriented,n,p,hx,hy,cy]⟩
  · intro u
    unfold p
    split
    · exact db u
    split
    · subst u; rw [d.symm]; exact dist
    · exact dg u
  · intro e he
    by_cases h : G.l e ∈ U
    · have h' := (cl e he).mp h
      exact (ab e he).imp (left _ _ h h') (left _ _ h' h)
    · have h' := mt (cl e he).mpr h
      exact (cg e he).imp (right _ _ h h') (right _ _ h' h)

variable [Fintype V]

theorem join (s : Finset E) (f : G.forest d s) (U : Finset V) (cl : G.closed s U)
    (e : E) (cross : ¬(G.l e ∈ U ↔ G.r e ∈ U)) (dist : d.D (G.l e) (G.r e) ≤ 1) :
    G.forest d (insert e s) := by
  intro z
  have aux (W : Finset V) (hw : G.closed s W) (hz : z ∈ W)
      (hc : ¬(G.l e ∈ W ↔ G.r e ∈ W)) :
      ∃ (n : V → ℕ) (p : V → V), n z = 0 ∧ (∀ u, d.D u (p u) ≤ 1) ∧
      ∀ i ∈ insert e s, oriented n p (G.l i) (G.r i) ∨ oriented n p (G.r i) (G.l i) := by
    by_cases h : G.l e ∈ W
    · have h' : G.r e ∉ W := fun r => hc (iff_of_true h r)
      obtain ⟨n,p,hn,hp,hs,he⟩ := G.graft d s f W hw z _ _ hz h h' dist
      exact ⟨n,p,hn,hp,by simp only [forall_mem_insert]; exact ⟨Or.inl he,hs⟩⟩
    · have h' : G.r e ∈ W := by by_contra r; exact hc (iff_of_false h r)
      rw [d.symm] at dist
      obtain ⟨n,p,hn,hp,hs,he⟩ := G.graft d s f W hw z _ _ hz h' h dist
      exact ⟨n,p,hn,hp,by simp only [forall_mem_insert]; exact ⟨Or.inr he,hs⟩⟩
  by_cases hz : z ∈ U
  · exact aux U cl hz cross
  · apply aux Uᶜ _ (mem_compl.mpr hz)
    · simp only [mem_compl]; tauto
    · intro i hi; simp [cl i hi]

def spans (s t : Finset E) := ∀ U, G.closed t U → G.closed s U

theorem extend (s b : Finset E) (sub : b ⊆ s) (base : G.forest d b)
    (unit : ∀ i ∈ s, d.D (G.l i) (G.r i) ≤ 1) :
    ∃ t, b ⊆ t ∧ t ⊆ s ∧ G.forest d t ∧ G.spans s t := by
  let candidates := s.powerset.filter fun t => b ⊆ t ∧ G.forest d t
  have hb : b ∈ candidates := mem_filter.mpr ⟨mem_powerset.mpr sub,Subset.rfl,base⟩
  obtain ⟨t,ht,hm⟩ := exists_max_image candidates Finset.card ⟨b,hb⟩
  obtain ⟨hts,hbt,ft⟩ := mem_filter.mp ht
  refine ⟨t,hbt,mem_powerset.mp hts,ft,?_⟩
  intro U cl e he
  by_contra cross
  have hne : e ∉ t := fun h => cross (cl e h)
  have hi : insert e t ∈ candidates := mem_filter.mpr
    ⟨mem_powerset.mpr (insert_subset he (mem_powerset.mp hts)),hbt.trans (subset_insert _ _),
      G.join d t ft U cl e cross (unit e he)⟩
  have h := hm _ hi
  rw [card_insert_of_notMem hne] at h
  omega

def inside (s : Finset E) (U : Finset V) := s.filter (fun e => G.l e ∈ U ∧ G.r e ∈ U)

omit [Fintype V] in
theorem connectedCount (t : Finset E) (U : Finset V) (hne : U.Nonempty)
    (conn : ∀ W : Finset V, W ⊆ U → W.Nonempty → W ≠ U →
      ∃ e ∈ G.inside t U, ¬(G.l e ∈ W ↔ G.r e ∈ W)) :
    U.card ≤ (G.inside t U).card + 1 := by
  have grow (W : Finset V) (hw : W ⊆ U) (ne : W.Nonempty) :
      U.card + (G.inside t W).card ≤ W.card + (G.inside t U).card := by
    induction he : U.card - W.card using Nat.strong_induction_on generalizing W with
    | h n ih =>
      by_cases eq : W = U
      · subst W; exact le_rfl
      obtain ⟨e,he',hc⟩ := conn W hw ne eq
      obtain ⟨et,el,er⟩ := mem_filter.mp he'
      have more : ∃ x ∈ U, x ∉ W ∧ G.l e ∈ insert x W ∧ G.r e ∈ insert x W := by
        by_cases h : G.l e ∈ W
        · exact ⟨_,er,fun r => hc (iff_of_true h r),mem_insert_of_mem h,mem_insert_self _ _⟩
        · exact ⟨_,el,h,mem_insert_self _ _,mem_insert_of_mem (by
            by_contra r;exact hc (iff_of_false h r))⟩
      obtain ⟨x,xu,xw,hl,hr⟩ := more
      have sub : G.inside t W ⊂ G.inside t (insert x W) := by
        constructor
        · intro i hi
          obtain ⟨it,il,ir⟩ := mem_filter.mp hi
          exact mem_filter.mpr ⟨it,mem_insert_of_mem il,mem_insert_of_mem ir⟩
        · intro hh
          obtain ⟨_,l,r⟩ := mem_filter.mp (hh (mem_filter.mpr ⟨et,hl,hr⟩))
          exact hc (iff_of_true l r)
      have a := card_lt_card sub
      have b := card_insert_of_notMem xw
      have c := card_lt_card (show W ⊂ U from Finset.ssubset_iff_subset_ne.mpr ⟨hw,eq⟩)
      have h := ih _ (show U.card - (insert x W).card < n by omega)
        _ (insert_subset xu hw) (insert_nonempty _ _) rfl
      omega
  obtain ⟨x,hx⟩ := hne
  have h := grow {x} (singleton_subset_iff.mpr hx) (singleton_nonempty _)
  rw [card_singleton] at h
  omega
end Network
end Gap
