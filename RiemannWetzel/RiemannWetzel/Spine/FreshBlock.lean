import RiemannWetzel.Spine.FreshSymmetry

/-!
Choose active indices past a fixed initial segment after the mask degree
has been determined. For the unrestricted support, the full open movement
intervals suffice. At the two endpoints of one interval only its own
monic factor changes sign.
-/
noncomputable section
namespace RiemannWetzel.Spectrum
open Set Filter Polynomial
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {D : Spectrum} {b : Config}

private theorem fresh_indices (hx : D.XiExpansion) (hb : D.allowed univ b)
    (N m : ℕ) (s : ℂ) :
    ∃ slot : Fin m → ℕ, StrictMono slot ∧ (∀ i, N < slot i) ∧
      (∀ i, slot i ∈ D.active univ) ∧ (∀ i, ‖(s-half)^2‖ < b (slot i)) := by
  let p : ℕ → Prop := fun j => j ∈ D.active univ
  have hp : (Set.ofPred p).Infinite :=
    active_inf (bx03 hx) (all_heights_infinite (bx03 hx))
  obtain ⟨K,hK⟩ := eventually_atTop.1 (D.escapes.eventually (eventually_gt_atTop ‖s-half‖))
  let M := max (N+1) K
  let slot : Fin m → ℕ := fun i => Nat.nth p (M + i.val)
  have hlarge (i : Fin m) : M ≤ slot i :=
    (Nat.le_add_right M i.val).trans ((Nat.nth_strictMono hp).id_le _)
  have hactive (i : Fin m) : slot i ∈ D.active univ :=
    Nat.nth_mem_of_infinite hp (M + i.val)
  refine ⟨slot, ?_, ?_, hactive, ?_⟩
  · intro i j h
    have hij : i.val < j.val := h
    exact Nat.nth_strictMono hp (show M + i.val < M + j.val by omega)
  · intro i
    exact lt_of_lt_of_le (Nat.lt_succ_self N) ((le_max_left _ _).trans (hlarge i))
  · intro i
    have hg : ‖s-half‖ < D.g (slot i) :=
      hK _ ((le_max_right _ _).trans (hlarge i))
    rw [norm_pow]
    refine lt_trans ?_ (active_strict hb (hactive i)).1
    unfold a
    exact pow_lt_pow_left₀ hg (norm_nonneg _) (by decide : (2 : ℕ) ≠ 0)

private theorem block_crossing {m : ℕ} (u lo hi : Fin m → ℝ)
    (hmid : ∀ i, lo i + u i < 0 ∧ 0 < hi i + u i)
    (hsep : ∀ ⦃i j⦄, i < j → hi j ≤ lo i) (i : Fin m) :
    (∏ j, (X + C (u j))).eval (lo i) * (∏ j, (X + C (u j))).eval (hi i) < 0 := by
  classical
  have hlen : lo i < hi i := by linarith [(hmid i).1, (hmid i).2]
  let f := fun j => (lo i + u j) * (hi i + u j)
  have hneg : f i < 0 := mul_neg_of_neg_of_pos (hmid i).1 (hmid i).2
  have hpos : 0 < ∏ j ∈ Finset.univ.erase i, f j := by
    refine Finset.prod_pos ?_
    intro j hj
    change 0 < (lo i + u j) * (hi i + u j)
    have hne := (Finset.mem_erase.mp hj).1
    rcases lt_or_gt_of_ne hne with h | h
    · have hlt : hi i ≤ lo j := hsep h
      exact mul_pos_of_neg_of_neg (by linarith [(hmid j).1]) (by linarith [(hmid j).1])
    · have hlt : hi j ≤ lo i := hsep h
      exact mul_pos (by linarith [(hmid j).2]) (by linarith [(hmid j).2])
  simp only [eval_prod, eval_add, eval_X, eval_C]
  rw [← Finset.prod_mul_distrib]
  change ∏ j, f j < 0
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i)]
  exact mul_neg_of_neg_of_pos hneg hpos

/-- No interpolation node is needed when selecting the disjoint movement
intervals, except that the extracted polynomial must be a unit at the
target squared point. The cutoff in `fresh_indices` ensures this. -/
theorem fresh_block (hx : D.XiExpansion) (hb : D.allowed univ b) (N : ℕ)
    (V : ℝ[X]) (s : ℂ) :
    ∃ (P : RootBlock) (slot : Fin P.size → ℕ), Function.Injective slot ∧
      (∀ i, N < slot i) ∧ P.mask = V ∧ P.base = monicPart b (Finset.univ.image slot) ∧
      (∀ i, ∀ x ∈ Ioo (P.lo i) (P.hi i), D.canMove univ (slot i) (-x)) ∧
      atSquare P.base s ≠ 0 := by
  classical
  let m := V.natDegree + 2
  obtain ⟨slot, hmono, hfresh, hactive, hlarge⟩ := fresh_indices hx hb N m s
  let u := fun i => b (slot i)
  let lo := fun i => -min (D.a (slot i) + 1) (D.a (slot i + 1))
  let hi := fun i => -D.a (slot i)
  have hmid (i : Fin m) : lo i + u i < 0 ∧ 0 < hi i + u i := by
    have hw := hb (slot i)
    unfold canMove at hw
    rw [if_pos (hactive i)] at hw
    have htop := lt_min hw.2.1 hw.2.2.1
    dsimp only [lo, hi, u]
    constructor <;> linarith [hw.1]
  have hsep {i j : Fin m} (h : i < j) : hi j ≤ lo i := by
    dsimp only [lo, hi]
    apply neg_le_neg
    exact (min_le_right _ _).trans (D.mono (Nat.succ_le_of_lt (hmono h)))
  have hdis : Pairwise (fun i j => Disjoint (Ioo (lo i) (hi i)) (Ioo (lo j) (hi j))) := by
    intro i j hne
    refine Set.disjoint_left.mpr ?_
    intro y hy hz
    rcases lt_or_gt_of_ne hne with h | h
    · exact (hy.1.trans hz.2).not_ge (hsep h)
    · exact (hz.1.trans hy.2).not_ge (hsep h)
  let P : RootBlock := {
    size := m
    base := ∏ i, (X + C (u i))
    mask := V
    monic := monic_prod_of_monic _ _ (fun i _ => monic_X_add_C (u i))
    degree := by
      rw [natDegree_prod_of_monic Finset.univ (fun i => X + C (u i))
        (fun i _ => monic_X_add_C (u i))]
      simp [natDegree_X_add_C]
    room := Nat.lt_succ_self _
    lo := lo
    hi := hi
    ordered := fun i => by linarith [(hmid i).1, (hmid i).2]
    separated := hdis
    crossing := block_crossing u lo hi hmid hsep
  }
  refine ⟨P, slot, hmono.injective, hfresh, rfl, ?_, ?_, ?_⟩
  · rw [monicPart, Finset.prod_image hmono.injective.injOn] <;> rfl
  · intro i x hx'
    change -min (D.a (slot i) + 1) (D.a (slot i + 1)) < x ∧ x < -D.a (slot i) at hx'
    have hlt : -x < min (D.a (slot i) + 1) (D.a (slot i + 1)) := by linarith [hx'.1]
    obtain ⟨ha,hb'⟩ := lt_min_iff.mp hlt
    unfold canMove
    rw [if_pos (hactive i)]
    exact ⟨by linarith [hx'.2], ha, hb', Real.sqrt (-x) + 1, by linarith, subset_univ _⟩
  · change atSquare (∏ i, (X + C (u i))) s ≠ 0
    rw [atSquare, Polynomial.map_prod, eval_prod]
    refine Finset.prod_ne_zero_iff.mpr ?_
    intro i _
    simp only [Polynomial.map_add, Polynomial.map_X, Polynomial.map_C,
      Complex.ofRealHom_eq_coe, eval_add, eval_X, eval_C]
    intro he
    have ht := congrArg Norm.norm (eq_neg_of_add_eq_zero_left he)
    have hu : 0 < u i := (norm_nonneg _).trans_lt (hlarge i)
    rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu] at ht
    exact (hlarge i).ne ht

end RiemannWetzel.Spectrum
end
