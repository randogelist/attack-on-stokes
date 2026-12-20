import FRONTIER_PRIME.Spine.ThreeForms

/-!
# A finite bound for triples with prescribed prime support

Remove one copy of a chosen prime from one of the three coordinates.
The smaller triple can retain the prime, so the resulting bound has
a term involving the original fiber. The hypothesis p > 3 absorbs it.
-/

noncomputable section
namespace FrontierPrime.TW

private abbrev Triple := ℕ × ℕ × ℕ

private def boxFiber (K : ℕ) (s : Finset ℕ) : Finset Triple :=
  ((Finset.Icc 1 K) ×ˢ ((Finset.Icc 1 K) ×ˢ (Finset.Icc 1 K))).filter
    (fun z => Nat.primeFactors (z.1 * z.2.1 * z.2.2) = s)

private def wt (z : Triple) : ℝ :=
  (1 / (z.1 : ℝ)) * (1 / (z.2.1 : ℝ)) * (1 / (z.2.2 : ℝ))

private def fiberMass (u : Finset Triple) : ℝ := ∑ z ∈ u, wt z

private theorem wt_nonneg (z : Triple) : 0 ≤ wt z := by
  unfold wt
  positivity

private theorem mass_mono {u v : Finset Triple} (h : u ⊆ v) : fiberMass u ≤ fiberMass v := by
  unfold fiberMass
  exact Finset.sum_le_sum_of_subset_of_nonneg h (fun z _ _ => wt_nonneg z)

private theorem mass_union (u v : Finset Triple) :
    fiberMass (u ∪ v) ≤ fiberMass u + fiberMass v := by
  unfold fiberMass
  rw [← Finset.sum_union_inter]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun z _ => wt_nonneg z)

private theorem box_mem {K a b c : ℕ} {s : Finset ℕ} :
    (a,b,c) ∈ boxFiber K s ↔
      a ∈ Finset.Icc 1 K ∧ b ∈ Finset.Icc 1 K ∧ c ∈ Finset.Icc 1 K ∧
      Nat.primeFactors (a*b*c) = s := by
  simp only [boxFiber, Finset.mem_filter, Finset.mem_product, and_assoc]

private theorem factor_one {a b : ℕ} (ha : 1 ≤ a) (h : a*b = 1) : a = 1 :=
  le_antisymm (Nat.le_of_dvd (by decide : 0 < 1) ⟨b, h.symm⟩) ha

private theorem empty_mass (K : ℕ) : fiberMass (boxFiber K ∅) ≤ 1 := by
  have hsub : boxFiber K ∅ ⊆ {(1,1,1)} := by
    rintro ⟨a,b,c⟩ hz
    obtain ⟨ha,hb,hc,hf⟩ := box_mem.mp hz
    have ha' : 0 < a := (Finset.mem_Icc.mp ha).1
    have hb' : 0 < b := (Finset.mem_Icc.mp hb).1
    have hc' : 0 < c := (Finset.mem_Icc.mp hc).1
    have hab := Nat.mul_pos ha' hb'
    have h := (Nat.primeFactors_eq_empty.mp hf).resolve_left (Nat.mul_pos hab hc').ne'
    have hab1 := factor_one hab h
    have ha1 := factor_one ha' hab1
    rw [hab1, one_mul] at h
    rw [ha1, one_mul] at hab1
    simp only [Finset.mem_singleton, ha1, hab1, h]
  exact (mass_mono hsub).trans_eq (by simp [fiberMass, wt])

private def firstMul (p : ℕ) (z : Triple) : Triple := (p*z.1, z.2.1, z.2.2)
private def secondMul (p : ℕ) (z : Triple) : Triple := (z.1, p*z.2.1, z.2.2)
private def thirdMul (p : ℕ) (z : Triple) : Triple := (z.1, z.2.1, p*z.2.2)

private theorem shrink {K p a : ℕ} (hp : 0 < p) (h : p*a ∈ Finset.Icc 1 K) :
    a ∈ Finset.Icc 1 K := by
  obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp h
  have hn : a ≠ 0 := by
    intro he
    rw [he, mul_zero] at hl
    omega
  have hle : a ≤ p*a := by
    simpa only [one_mul] using Nat.mul_le_mul_right a (show 1 ≤ p from hp)
  exact Finset.mem_Icc.mpr ⟨by omega, hle.trans hu⟩

private theorem smaller_mem {p K a b c : ℕ} {s : Finset ℕ}
    (hp : Nat.Prime p) (hps : p ∉ s)
    (ha : a ∈ Finset.Icc 1 K) (hb : b ∈ Finset.Icc 1 K) (hc : c ∈ Finset.Icc 1 K)
    (hf : Nat.primeFactors (p * (a*b*c)) = insert p s) :
    (a,b,c) ∈ boxFiber K (insert p s) ∪ boxFiber K s := by
  have hn : 0 < a*b*c :=
    Nat.mul_pos (Nat.mul_pos (Finset.mem_Icc.mp ha).1 (Finset.mem_Icc.mp hb).1)
      (Finset.mem_Icc.mp hc).1
  rw [Nat.primeFactors_mul hp.ne_zero hn.ne', hp.primeFactors] at hf
  have other (q : ℕ) (hq : q ≠ p) : q ∈ Nat.primeFactors (a*b*c) ↔ q ∈ s := by
    have hq' : q ∈ ({p} : Finset ℕ) ∪ Nat.primeFactors (a*b*c) ↔ q ∈ insert p s := by
      rw [hf]
    simpa only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert, hq, false_or]
      using hq'
  apply Finset.mem_union.mpr
  by_cases hm : p ∈ Nat.primeFactors (a*b*c)
  · left
    refine box_mem.mpr ⟨ha,hb,hc,?_⟩
    ext q
    by_cases hq : q = p
    · subst q
      exact iff_of_true hm (Finset.mem_insert_self _ _)
    · simpa only [Finset.mem_insert, hq, false_or] using other q hq
  · right
    refine box_mem.mpr ⟨ha,hb,hc,?_⟩
    ext q
    by_cases hq : q = p
    · subst q
      exact iff_of_false hm hps
    · exact other q hq

private theorem cover (K : ℕ) {p : ℕ} {s : Finset ℕ}
    (hp : Nat.Prime p) (hps : p ∉ s) :
    let u := boxFiber K (insert p s) ∪ boxFiber K s
    boxFiber K (insert p s) ⊆
      (u.image (firstMul p) ∪ u.image (secondMul p)) ∪ u.image (thirdMul p) := by
  dsimp only
  rintro ⟨a,b,c⟩ hz
  obtain ⟨ha,hb,hc,hf⟩ := box_mem.mp hz
  have hd : p ∣ a*b*c := Nat.dvd_of_mem_primeFactors (by
    rw [hf]
    exact Finset.mem_insert_self _ _)
  rcases hp.dvd_mul.mp hd with hab | hpc
  · apply Finset.mem_union.mpr
    left
    apply Finset.mem_union.mpr
    rcases hp.dvd_mul.mp hab with hpa | hpb
    · obtain ⟨r,rfl⟩ := hpa
      left
      refine Finset.mem_image.mpr ⟨(r,b,c),?_,rfl⟩
      apply smaller_mem hp hps (shrink hp.pos ha) hb hc
      rwa [show p*r*b*c = p*(r*b*c) by ring] at hf
    · obtain ⟨r,rfl⟩ := hpb
      right
      refine Finset.mem_image.mpr ⟨(a,r,c),?_,rfl⟩
      apply smaller_mem hp hps ha (shrink hp.pos hb) hc
      rwa [show a*(p*r)*c = p*(a*r*c) by ring] at hf
  · obtain ⟨r,rfl⟩ := hpc
    refine Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨(a,b,r),?_,rfl⟩))
    apply smaller_mem hp hps ha hb (shrink hp.pos hc)
    rwa [show a*b*(p*r) = p*(a*b*r) by ring] at hf

private theorem mass_image (u : Finset Triple) (p : ℕ) (f : Triple → Triple)
    (hi : Function.Injective f) (hw : ∀ z, wt (f z) = wt z / (p : ℝ)) :
    fiberMass (u.image f) = fiberMass u / (p : ℝ) := by
  unfold fiberMass
  rw [Finset.sum_image hi.injOn, Finset.sum_div]
  exact Finset.sum_congr rfl fun z _ => hw z

private theorem images_bound (u : Finset Triple) {p : ℕ} (hp : Nat.Prime p) :
    fiberMass ((u.image (firstMul p) ∪ u.image (secondMul p)) ∪ u.image (thirdMul p)) ≤
      3 * fiberMass u / (p : ℝ) := by
  have h₁ : fiberMass (u.image (firstMul p)) = fiberMass u / (p : ℝ) := by
    apply mass_image
    · rintro ⟨a,b,c⟩ ⟨x,y,z⟩ he
      simp only [firstMul, Prod.mk.injEq] at he ⊢
      exact ⟨mul_left_cancel₀ hp.ne_zero he.1, he.2⟩
    · intro z
      simp only [wt, firstMul, Nat.cast_mul, div_eq_mul_inv, mul_inv_rev]
      ring
  have h₂ : fiberMass (u.image (secondMul p)) = fiberMass u / (p : ℝ) := by
    apply mass_image
    · rintro ⟨a,b,c⟩ ⟨x,y,z⟩ he
      simp only [secondMul, Prod.mk.injEq] at he ⊢
      exact ⟨he.1, mul_left_cancel₀ hp.ne_zero he.2.1, he.2.2⟩
    · intro z
      simp only [wt, secondMul, Nat.cast_mul, div_eq_mul_inv, mul_inv_rev]
      ring
  have h₃ : fiberMass (u.image (thirdMul p)) = fiberMass u / (p : ℝ) := by
    apply mass_image
    · rintro ⟨a,b,c⟩ ⟨x,y,z⟩ he
      simp only [thirdMul, Prod.mk.injEq] at he ⊢
      exact ⟨he.1, he.2.1, mul_left_cancel₀ hp.ne_zero he.2.2⟩
    · intro z
      simp only [wt, thirdMul, Nat.cast_mul, div_eq_mul_inv, mul_inv_rev]
      ring
  refine (mass_union _ _).trans ?_
  refine (add_le_add (mass_union _ _) le_rfl).trans ?_
  rw [h₁, h₂, h₃]
  exact le_of_eq (by ring)

private theorem step_mass (K : ℕ) {p : ℕ} {s : Finset ℕ}
    (hp : Nat.Prime p) (hps : p ∉ s) (h3 : 3 < p) :
    fiberMass (boxFiber K (insert p s)) ≤ 3 / ((p : ℝ) - 3) * fiberMass (boxFiber K s) := by
  have h3' : (3 : ℝ) < p := by exact_mod_cast h3
  have hp' : (0 : ℝ) < p := by linarith
  have h : fiberMass (boxFiber K (insert p s)) ≤
      3 * (fiberMass (boxFiber K (insert p s)) + fiberMass (boxFiber K s)) / (p : ℝ) := by
    refine (mass_mono (cover K hp hps)).trans ((images_bound _ hp).trans ?_)
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mass_union _ _) (by norm_num)) hp'.le
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (sub_pos.mpr h3')).mpr
  linarith only [(le_div_iff₀ hp').mp h]

/-- Sum of the reciprocal weights of triples having exactly the specified
prime support.  All three coordinates range independently from 1 to K. -/
theorem fiber_le (K : ℕ) (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p ∧ 3 < p) :
    (∑ z ∈ ((Finset.Icc 1 K) ×ˢ ((Finset.Icc 1 K) ×ˢ (Finset.Icc 1 K))).filter
        (fun z => Nat.primeFactors (z.1*z.2.1*z.2.2) = s),
      (1 / (z.1 : ℝ)) * (1 / (z.2.1 : ℝ)) * (1 / (z.2.2 : ℝ))) ≤
      ∏ p ∈ s, (3 : ℝ) / ((p : ℝ) - 3) := by
  change fiberMass (boxFiber K s) ≤ _
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    exact empty_mass K
  | @insert p s hps ih =>
    obtain ⟨hp,h3⟩ := hs p (Finset.mem_insert_self _ _)
    have hs' : ∀ q ∈ s, Nat.Prime q ∧ 3 < q :=
      fun q hq => hs q (Finset.mem_insert.mpr (Or.inr hq))
    have h3' : (3 : ℝ) < p := by exact_mod_cast h3
    rw [Finset.prod_insert hps]
    exact (step_mass K hp hps h3).trans
      (mul_le_mul_of_nonneg_left (ih hs') (div_nonneg (by norm_num) (sub_pos.mpr h3').le))

end FrontierPrime.TW
end
