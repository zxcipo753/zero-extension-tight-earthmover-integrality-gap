module
public import Gap.Paths

@[expose] public section
noncomputable section
namespace Gap
open Finset
open scoped Classical
namespace Network
variable {V E W H F : Type} [Fintype V] [Fintype E] [Fintype W] [Fintype H]
  (G : Network V E) (P : Network W H) (p : Paths G.adj) (r : Paths P.adj)

theorem smallBall [Nonempty V] (reg : G.Regular) {l : ℕ} (hl : 1310720000000 ≤ l)
    (sp : G.localSparse l) (z : V) : Nonempty (Region p.dist.D l 0 (ballPairs p.dist (a*l) z)) := by
  let S := G.neighborhood p {z} (l/2048)
  have b : S.card^10 ≤ (2^l)^9 := by
    have h := G.volume reg p {z} (l/2048)
    rw [card_singleton,one_mul] at h
    apply (Nat.pow_le_pow_left h 10).trans
    rw [← pow_mul,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨G.region p S l (fun U hu => sp U ((Nat.pow_le_pow_left (card_le_card hu) _).trans b))
    _ id 0 (fun _ _ => by simp) _ ?_⟩
  rintro x y ⟨hx,_,hy⟩
  refine ⟨le_rfl,?_⟩
  intro w hw
  apply (G.inBall _ _ _ _).mpr
  refine ⟨z,mem_singleton_self _,Nat.le_div_iff_mul_le (by decide) |>.mpr ?_⟩
  change p.len x w ≤ p.len x y at hw
  have h := (p.triangle z x w).trans (Nat.add_le_add_left hw _)
  rw [p.sym z x] at h
  change (p.len x z : ℝ) ≤ _ at hx
  change (p.len x y : ℝ) ≤ _ at hy
  have c : (p.len x z + (p.len x y:ℝ))*2048 ≤ l := by
    unfold a at *
    linarith [show (1310720000000:ℝ) ≤ l by exact_mod_cast hl]
  exact (Nat.mul_le_mul_right _ h).trans (by exact_mod_cast c)

def capped (π : V → W) (l : ℕ) := ∀ U : Finset V,
  (∀ w, (U.filter fun v => π v = w).card^10 ≤ (2^l)^9) → G.thin l U

def heavy (π : V → W) (l : ℕ) (U : Finset V) :=
  univ.filter fun w => 2^(l/2) < (U.filter fun v => π v = w).card

omit [Fintype V] in
theorem pack (π : V → W) (l : ℕ) (U : Finset V) :
    (heavy π l U).card * 2^(l/2) ≤ U.card := by
  let D := fun w => U.filter fun v => π v = w
  have hd : Set.PairwiseDisjoint (heavy π l U : Set W) D := by
    intro x _ y _ ne
    exact disjoint_left.mpr fun v hx hy => ne ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2)
  calc
    _ = ∑ _ ∈ heavy π l U, 2^(l/2) := by rw [sum_const,smul_eq_mul]
    _ ≤ ∑ w ∈ heavy π l U, (D w).card := sum_le_sum fun _ hw => (mem_filter.mp hw).2.le
    _ = _ := (card_biUnion hd).symm
    _ ≤ _ := card_le_card (biUnion_subset.mpr fun _ _ => filter_subset _ _)

variable (π : V → W) (l : ℕ)
def coord (R : Finset W) (m : ℕ) (v : V) :=
  if h : R.Nonempty then R.inf' h (fun w => r.len (π v) w) else 3*m+1

omit [Fintype V] [Fintype W] [Fintype H] in
theorem coordLip (R : Finset W) (m : ℕ) (x y : V) :
    coord P r π R m x ≤ coord P r π R m y + r.len (π x) (π y) := by
  unfold coord
  split
  · rename_i h
    obtain ⟨z,hz,e⟩ := exists_mem_eq_inf' h (fun w => r.len (π y) w)
    rw [e,add_comm]
    exact (inf'_le _ hz).trans (r.triangle _ _ _)
  · omega

omit [Fintype V] [Fintype W] [Fintype H] in
theorem coordNear (R : Finset W) (m : ℕ) (v : V) (h : coord P r π R m v ≤ 2*m) :
    ∃ w ∈ R, r.len w (π v) ≤ 2*m := by
  unfold coord at h
  split at h
  · rename_i hn
    obtain ⟨z,hz,e⟩ := exists_mem_eq_inf' hn (fun w => r.len (π v) w)
    exact ⟨z,hz,by rw [r.sym,← e]; exact h⟩
  · omega

variable [Nonempty V] [Nonempty W] [Fintype F]

theorem level (hl : 1310720000000 ≤ l) (size : Fintype.card F = 2^l)
    (reg : G.Regular) (base : P.Regular) (sp : G.capped π l) (prev : P.localSparse l)
    (proj : ∀ x y, r.len (π x) (π y) ≤ p.len x y)
    (back : ∀ x y, p.dist.D x y ≤ r.dist.D (π x) (π y) + 1000*l) :
    Nonempty (OneLevel p.dist F l) := by
  have localSp : G.localSparse l := fun U hu => sp U fun _ =>
    (Nat.pow_le_pow_left (card_filter_le _ _) _).trans hu
  apply oneLevel p.dist l hl _ (G.smallBall p reg hl localSp)
  intro f
  let m := l/2048
  let U := G.neighborhood p (univ.image f) m
  let R := heavy π l U
  let S := P.neighborhood r R (3*m)
  let A := U.filter fun x => π x ∉ R
  have bound : U.card ≤ 2^(l+1+8*m) := by
    have b : (univ.image f).card ≤ 2^(l+1) := by
      apply card_image_le.trans
      rw [card_univ,Fintype.card_sum,size,pow_succ,mul_two]
    rw [pow_add]
    exact (G.volume reg p _ m).trans (Nat.mul_le_mul_right _ b)
  have small : S.card^10 ≤ (2^l)^9 := by
    have br : R.card ≤ 2^(l+1+8*m-l/2) := by
      apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 2^(l/2))
      rw [← pow_add,Nat.sub_add_cancel (by omega)]
      exact (pack π l U).trans bound
    have a1 := (P.volume base r R (3*m)).trans (Nat.mul_le_mul_right _ br)
    rw [← pow_add] at a1
    apply (Nat.pow_le_pow_left a1 10).trans
    rw [← pow_mul,← pow_mul]
    unfold m
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have farSparse (B : Finset V) (hb : B ⊆ A) : G.thin l B := by
    apply sp
    intro w
    by_cases hw : w ∈ R
    · have e : (B.filter fun v => π v = w) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro v hv
        obtain ⟨hv,he⟩ := mem_filter.mp hv
        exact (mem_filter.mp (hb hv)).2 (he.symm ▸ hw)
      rw [e,card_empty,zero_pow (by decide)]
      exact Nat.zero_le _
    · have d : (U.filter fun v => π v = w).card ≤ 2^(l/2) :=
        le_of_not_gt fun h => hw (mem_filter.mpr ⟨mem_univ _,h⟩)
      have b := (card_le_card (filter_subset_filter (fun v => π v = w)
        (hb.trans (filter_subset _ U)))).trans d
      apply (Nat.pow_le_pow_left b 10).trans
      rw [← pow_mul,← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)
  let u := coord P r π R m
  refine ⟨{u := fun x => u (f x)
           lip := fun x y => ?_
           near := P.region r S l (fun B h => prev B
             ((Nat.pow_le_pow_left (card_le_card h) _).trans small)) _ (π ∘ f)
             _ (fun x y => back _ _) _ ?_
           far := G.region p A l farSparse _ f _ (fun _ _ => le_add_of_nonneg_right (by positivity)) _ ?_}⟩
  · change (u (f x) : ℝ) ≤ u (f y) + (p.len (f x) (f y) : ℝ)
    exact_mod_cast (coordLip P r π R m (f x) (f y)).trans (Nat.add_le_add_left (proj _ _) _)
  · rintro x y ⟨h,hx,_⟩
    have k : p.len (f x) (f y) ≤ m := Nat.cast_le.mp h
    refine ⟨Nat.cast_le.mpr (proj _ _),?_⟩
    intro z hz
    obtain ⟨w,hw,hw'⟩ := coordNear P r π R m _ hx
    have le := hz.trans ((proj _ _).trans k)
    apply (P.inBall _ _ _ _).mpr
    exact ⟨w,hw,(r.triangle _ (π (f x)) _).trans
      ((Nat.add_le_add hw' le).trans (by omega))⟩
  · rintro x y ⟨h,hx,_⟩
    have k : p.len (f x) (f y) ≤ m := Nat.cast_le.mp h
    refine ⟨le_rfl,?_⟩
    intro z hz
    have hz' := hz.trans k
    apply mem_filter.mpr
    refine ⟨(G.inBall _ _ _ _).mpr ⟨_,mem_image_of_mem _ (mem_univ x),hz'⟩,?_⟩
    intro hR
    apply hx.not_ge
    change coord P r π R m (f x) ≤ m
    rw [coord,dite_eq_left (show R.Nonempty from ⟨_,hR⟩)]
    exact (inf'_le _ hR).trans ((proj _ _).trans hz')
end Network
end Gap
