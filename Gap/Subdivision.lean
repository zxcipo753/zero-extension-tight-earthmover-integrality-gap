module
public import Gap.Neighborhood

@[expose] public section
noncomputable section
namespace Gap
open Finset Sum
open scoped Classical
namespace Network
variable {V E : Type} (G : Network V E)
structure Width where
  n : ℕ
  minLength : 4 ≤ n
attribute [class] Width
def width [h : Width] := h.n
variable [Width]
instance : NeZero width := ⟨by have h : 4 ≤ width := Width.minLength _; omega⟩
abbrev Node (V E : Type) := V ⊕ E × Fin (width-1)
abbrev Seg (E : Type) := E × Fin width

omit [Width] in
theorem ends {i : E} {s : Finset E} {U : Finset V} (h : i ∈ G.inside s U) :
    G.l i ∈ U ∧ G.r i ∈ U := (mem_filter.mp h).2

theorem long : 4 ≤ width := Width.minLength _

def pt (e : E) (j : ℕ) : Node V E :=
  if hz : j = 0 then inl (G.l e) else if h : j < width then
    inr (e,⟨j-1,Nat.sub_lt_sub_right (Nat.succ_le_of_lt (Nat.pos_of_ne_zero hz)) h⟩) else inl (G.r e)

@[simp] theorem beginPt (e : E) : G.pt e 0 = inl (G.l e) := by simp [pt]
@[simp] theorem endPt (e : E) : G.pt e width = inl (G.r e) := by
  simp [pt,NeZero.ne width]

theorem middle (e : E) (i : Fin (width-1)) : G.pt e (i.val+1) = inr (e,i) := by
  have h : i.val+1 < width := by omega
  simp [pt,h]

def sub : Network (Node V E) (Seg E) :=
  ⟨fun i => G.pt i.1 i.2.val,fun i => G.pt i.1 (i.2.val+1)⟩

def place : Node V E → ℕ
  | inl _ => 0
  | inr i => i.2.val+1

theorem atPos (e : E) (j : ℕ) (h : j < width) :
    place (G.pt e j) = j := by
  by_cases hj : j = 0
  · simp [hj,place]
  simp [pt,hj,h,place,Nat.sub_add_cancel (Nat.one_le_of_lt (Nat.pos_of_ne_zero hj))]

theorem atNext (e : E) (j : ℕ) (h : j < width) :
    place (G.pt e (j+1)) = if j+1 = width then 0 else j+1 := by
  split
  · rename_i he; rw [he,endPt]; rfl
  · exact G.atPos _ _ (by omega)

theorem sameRow {e f : E} {j k : ℕ} (a : 0 < j) (b : j < width)
    (c : 0 < k) (d : k < width) (h : G.pt e j = G.pt f k) : e = f ∧ j = k := by
  have he := congrArg place h
  rw [G.atPos _ _ b,G.atPos _ _ d] at he
  simp only [pt,dite_eq_right a.ne',dite_eq_right c.ne',dite_eq_left b,dite_eq_left d,
    inr.injEq,Prod.mk.injEq] at h
  exact ⟨h.1,he⟩

theorem subReg (reg : G.Regular) : G.sub.Regular := by
  obtain ⟨cl,hl⟩ := reg.left
  obtain ⟨cr,hr⟩ := reg.right
  refine ⟨⟨fun i => cl i.1,?_⟩,⟨fun i => cr i.1,?_⟩,?_,?_⟩
  · rintro ⟨e,j⟩ ⟨f,k⟩ h
    change (G.pt e j.val,cl e) = (G.pt f k.val,cl f) at h
    obtain ⟨he,hc⟩ := Prod.mk.inj h
    have pos := congrArg place he
    rw [G.atPos _ _ j.isLt,G.atPos _ _ k.isLt] at pos
    obtain rfl := Fin.ext pos
    have ef : e = f := by
      by_cases h : j.val = 0
      · rw [h,beginPt,beginPt] at he
        exact hl (Prod.ext (inl.inj he) hc)
      · exact (G.sameRow (by omega) j.isLt (by omega) j.isLt he).1
    rw [ef]
  · rintro ⟨e,j⟩ ⟨f,k⟩ h
    change (G.pt e (j.val+1),cr e) = (G.pt f (k.val+1),cr f) at h
    obtain ⟨he,hc⟩ := Prod.mk.inj h
    have pos := congrArg place he
    rw [G.atNext _ _ j.isLt,G.atNext _ _ k.isLt] at pos
    have jk : j.val = k.val := by split_ifs at pos <;> omega
    obtain rfl := Fin.ext jk
    have ef : e = f := by
      by_cases h : j.val+1 = width
      · rw [h,endPt,endPt] at he
        exact hr (Prod.ext (inl.inj he) hc)
      · exact (G.sameRow (by omega) (by omega) (by omega) (by omega) he).1
    rw [ef]
  · rintro (x|⟨e,i⟩)
    · obtain ⟨e,h|h⟩ := reg.incident x
      · exact ⟨(e,0),Or.inl (by simp [sub,h])⟩
      · refine ⟨(e,⟨width-1,by have := long; omega⟩),Or.inr ?_⟩
        change G.pt e (width-1+1) = _
        rw [Nat.sub_add_cancel (by have := long; omega),endPt,h]
    · exact ⟨(e,⟨i.val+1,by omega⟩),Or.inl (G.middle _ _)⟩
  · rintro ⟨e,j⟩ h
    change G.pt e j.val = G.pt e (j.val+1) at h
    have hh := congrArg place h
    rw [G.atPos _ _ j.isLt,G.atNext _ _ j.isLt] at hh
    have := long
    split at hh <;> omega

variable [Fintype V] [Fintype E]
def old (U : Finset (Node V E)) := univ.filter fun v : V => inl v ∈ U
def innerNodes (U : Finset (Node V E)) := U.filter fun v => place v ≠ 0

omit [Fintype E] in
theorem splitNodes (U : Finset (Node V E)) :
    (old U).card + (innerNodes U).card = U.card := by
  have e : (old U).image inl = U.filter (fun v => place v = 0) := by
    ext x
    rw [mem_filter]
    cases x <;> simp [old,place]
  have h := card_filter_add_card_filter_not (s := U) (fun v => place v = 0)
  rw [← e,card_image_of_injective _ inl_injective] at h
  exact h

def assign (U : Finset (Node V E)) (i : Seg E) : Node V E ⊕ E :=
  if G.l i.1 ∈ old U then
    if i.2.val+1 = width then inr i.1 else inl (G.sub.r i)
  else inl (G.sub.l i)

omit [Fintype E] in
theorem assignSpec (U : Finset (Node V E)) (e : E) (j : Fin width)
    (hl : G.pt e j.val ∈ U) (hr : G.pt e (j.val+1) ∈ U) :
    (G.assign U (e,j) = inr e ∧ G.l e ∈ old U ∧ G.r e ∈ old U ∧ j.val+1 = width) ∨
    ∃ k, 0 < k ∧ k < width ∧ G.assign U (e,j) = inl (G.pt e k) ∧ G.pt e k ∈ U ∧
      k = if G.l e ∈ old U then j.val+1 else j.val := by
  by_cases h : G.l e ∈ old U
  · by_cases t : j.val+1 = width
    · rw [t,endPt] at hr
      exact Or.inl ⟨by simp [assign,h,t],h,mem_filter.mpr ⟨mem_univ _,hr⟩,t⟩
    · exact Or.inr ⟨j.val+1,by omega,by omega,by simp [assign,h,t,sub],hr,by simp [h]⟩
  · have h0 : 0 < j.val := by
      by_contra! hh
      rw [Nat.eq_zero_of_le_zero hh,beginPt] at hl
      exact h (mem_filter.mpr ⟨mem_univ _,hl⟩)
    exact Or.inr ⟨j.val,h0,j.isLt,by simp [assign,h,sub],hl,by simp [h]⟩

theorem chargeCount (U : Finset (Node V E)) :
    (G.sub.inside univ U).card ≤ (innerNodes U).card + (G.inside univ (old U)).card := by
  rw [← card_disjSum]
  apply card_le_card_of_injOn (G.assign U)
  · rintro ⟨e,j⟩ h
    obtain ⟨hl,hr⟩ := G.sub.ends h
    rcases G.assignSpec U e j hl hr with ⟨eq,a,b,_⟩|⟨k,a,b,eq,c,_⟩
    · simp only [mem_coe,eq,inr_mem_disjSum]
      exact mem_filter.mpr ⟨mem_univ _,a,b⟩
    · simp only [mem_coe,eq,inl_mem_disjSum]
      exact mem_filter.mpr ⟨c,by rw [G.atPos _ _ b];omega⟩
  · rintro ⟨e,j⟩ h ⟨f,k⟩ h' he
    obtain ⟨hl,hr⟩ := G.sub.ends h
    obtain ⟨hl',hr'⟩ := G.sub.ends h'
    rcases G.assignSpec U e j hl hr with ⟨eq,_,_,a⟩|⟨m,a,b,eq,_,c⟩ <;>
      rcases G.assignSpec U f k hl' hr' with ⟨eq',_,_,a'⟩|⟨n,a',b',eq',_,c'⟩ <;>
      rw [eq,eq'] at he
    · exact Prod.ext (inr.inj he) (Fin.ext (show j.val = k.val by omega))
    · contradiction
    · contradiction
    · obtain ⟨rfl,rfl⟩ := G.sameRow a b a' b' (inl.inj he)
      exact Prod.ext rfl (Fin.ext (show j.val = k.val by split_ifs at c c' <;> omega))

omit [Fintype V] in
theorem noCorners (U : Finset (Node V E)) (hu : ∀ v : V, inl v ∉ U) :
    (G.sub.inside univ U).card ≤ U.card-1 := by
  by_cases h : U.Nonempty
  · obtain ⟨x,hx,hmax⟩ := exists_max_image U place h
    have a : Set.InjOn G.sub.l ↑(G.sub.inside univ U) := by
      rintro ⟨e,j⟩ h ⟨f,k⟩ h' he
      have pos (e : E) (j : Fin width) (hh : (e,j) ∈ G.sub.inside univ U) : 0 < j.val := by
        have he : G.pt e j.val ∈ U := (G.sub.ends hh).1
        by_contra! h0
        rw [Nat.eq_zero_of_le_zero h0,beginPt] at he
        exact hu _ he
      obtain ⟨rfl,hk⟩ := G.sameRow (pos e j h) j.isLt (pos f k h') k.isLt he
      rw [Fin.ext hk]
    rw [← card_erase_of_mem hx]
    apply card_le_card_of_injOn G.sub.l _ a
    rintro ⟨e,j⟩ hj
    refine mem_erase.mpr ⟨?_,(G.sub.ends hj).1⟩
    intro he
    have hr : G.pt e (j.val+1) ∈ U := (G.sub.ends hj).2
    have b : j.val+1 < width := by
      by_contra! hh
      rw [show j.val+1 = width by omega,endPt] at hr
      exact hu _ hr
    have m := hmax _ hr
    change G.pt e j.val = x at he
    rw [← he,G.atPos _ _ b,G.atPos _ _ j.isLt] at m
    omega
  · rw [not_nonempty_iff_eq_empty.mp h]
    simp [inside]

theorem subSparse {l : ℕ} (sp : G.localSparse l) : G.sub.localSparse l := by
  intro U h
  have eq := splitNodes U
  unfold thin
  by_cases hc : (old U).Nonempty
  · have pos := card_pos.mpr hc
    have b := sp (old U) ((Nat.pow_le_pow_left (show (old U).card ≤ U.card by omega) _).trans h)
    unfold thin at b
    apply (Nat.mul_le_mul_left l (G.chargeCount U)).trans
    rw [mul_add,show U.card-1 = (innerNodes U).card + ((old U).card-1) by omega,mul_add]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) b
  · exact Nat.mul_le_mul (by omega) (G.noCorners U fun v hv =>
      hc ⟨v,mem_filter.mpr ⟨mem_univ _,hv⟩⟩)
end Network
end Gap
