import BUGEAUD_DURAND.ArithmeticReduction

/-! Exact coarse-scale rational packing. The native fine hit alphabet
projects to the coarser one with only one additional residual unit.
This gives a finite uniform local cap in the separation regime. -/
namespace BugeaudDurand.CoarsePacking

open Set
open scoped BigOperators ENNReal
open BugeaudDurand.Prefix BugeaudDurand.Cover BugeaudDurand.Grid
open BugeaudDurand.Boundary BugeaudDurand.ArithmeticReduction

noncomputable section

theorem BD_zeroExtended_prefix {h m : ℕ} (hh : h ≤ m) (a : Word m) :
    wordOfDigits (zeroExtended a) h = restrictWord hh a := by
  funext i
  change wordOfDigits (zeroExtended a) m (Fin.castLE hh i) = a (Fin.castLE hh i)
  rw [BD_zeroExtended_word]

/-- Every fine anchor lies inside its actual coarse ancestor cylinder. -/
theorem BD_fine_anchor_in_coarse {h m : ℕ} (hh : h ≤ m) (a : Word m) :
    cylinderAnchor a ∈ cylinderInterval (restrictWord hh a) := by
  rw [← BD_zeroExtended_value a,
    Real.ofDigits_eq_sum_add_ofDigits (zeroExtended a) h,
    BD_digit_prefix_sum (zeroExtended a) (BD_zeroExtended_allowed a) h,
    BD_zeroExtended_prefix hh a]
  have h0 := Real.ofDigits_nonneg (fun i : ℕ => zeroExtended a (i+h))
  have h1 := Real.ofDigits_le_one (fun i : ℕ => zeroExtended a (i+h))
  have hr := BD_cylinderRadius_pos h
  change cylinderAnchor (restrictWord hh a) ≤
      cylinderAnchor (restrictWord hh a)+cylinderRadius h*Real.ofDigits
        (fun i : ℕ => zeroExtended a (i+h)) ∧ _
  constructor
  · linarith [mul_nonneg hr.le h0]
  · change cylinderAnchor (restrictWord hh a)+cylinderRadius h*
        Real.ofDigits (fun i : ℕ => zeroExtended a (i+h)) ≤
      cylinderAnchor (restrictWord hh a)+cylinderRadius h
    linarith [mul_le_mul_of_nonneg_left h1 hr.le]

theorem BD_hit_near_anchor {m Q c : ℕ} (a : Word m) (hQ : 0 < Q)
    {qp : ℕ × ℕ} (hq : qp ∈ hitPairs Q c a) :
    |cylinderAnchor a-(qp.2:ℝ)/(qp.1:ℝ)| ≤ (c:ℝ)*cylinderRadius m := by
  have hd := BD_hit_data hq
  have hqR : (0:ℝ) < qp.1 := by exact_mod_cast hQ.trans_le hd.1
  have hM : (0:ℝ) < (3:ℝ)^m := by positivity
  have hr : |(qp.1:ℝ)*(ternaryNumerator a:ℝ)-(3:ℝ)^m*(qp.2:ℝ)| ≤
      (c:ℝ)*(qp.1:ℝ) := by exact_mod_cast hd.2.2.2.2
  rw [BD_scaled_residual _ _ _ _ hqR hM] at hr
  unfold cylinderAnchor cylinderRadius
  apply (mul_le_mul_iff_of_pos_left (mul_pos hqR hM)).mp
  calc
    _ ≤ (c:ℝ)*(qp.1:ℝ) := hr
    _ = _ := by field_simp <;> ring

/-- The arithmetic hit projection is exact: no averaging and no
irrationality assumption are used. -/
theorem BD_hit_projects_coarse {h m Q c : ℕ} (hh : h ≤ m) (a : Word m)
    (hQ : 0 < Q) {qp : ℕ × ℕ} (hq : qp ∈ hitPairs Q c a) :
    qp ∈ hitPairs Q (c+1) (restrictWord hh a) := by
  classical
  have hb := BD_hit_data hq
  have hqR : (0:ℝ) < qp.1 := by exact_mod_cast hQ.trans_le hb.1
  have hM : (0:ℝ) < (3:ℝ)^h := by positivity
  have hnear := BD_hit_near_anchor a hQ hq
  have hdist := BD_cylinder_distance (restrictWord hh a) (BD_fine_anchor_in_coarse hh a)
  have hc : |cylinderAnchor (restrictWord hh a)-(qp.2:ℝ)/(qp.1:ℝ)| ≤
      ((c:ℝ)+1)*cylinderRadius h := by
    calc
      _ = |(cylinderAnchor (restrictWord hh a)-cylinderAnchor a)+
          (cylinderAnchor a-(qp.2:ℝ)/(qp.1:ℝ))| := by congr 1; ring
      _ ≤ |cylinderAnchor (restrictWord hh a)-cylinderAnchor a|+
          |cylinderAnchor a-(qp.2:ℝ)/(qp.1:ℝ)| := abs_add_le _ _
      _ ≤ cylinderRadius h+(c:ℝ)*cylinderRadius m := by
        rw [abs_sub_comm (cylinderAnchor (restrictWord hh a))]
        exact add_le_add hdist hnear
      _ ≤ _ := by
        have hrr := mul_le_mul_of_nonneg_left (BD_radius_antitone hh) (Nat.cast_nonneg c)
        linarith
  have hr : |(qp.1:ℝ)*(ternaryNumerator (restrictWord hh a):ℝ)-
      (3:ℝ)^h*(qp.2:ℝ)| ≤ ((c:ℝ)+1)*(qp.1:ℝ) := by
    rw [BD_scaled_residual _ _ _ _ hqR hM]
    calc
      _ ≤ ((qp.1:ℝ)*(3:ℝ)^h)*(((c:ℝ)+1)*cylinderRadius h) :=
        mul_le_mul_of_nonneg_left hc (mul_pos hqR hM).le
      _ = _ := by unfold cylinderRadius; field_simp <;> ring
  have hrI : |(qp.1:ℤ)*(ternaryNumerator (restrictWord hh a):ℤ)-
      (3:ℤ)^h*(qp.2:ℤ)| ≤ ((c+1:ℕ):ℤ)*(qp.1:ℤ) := by
    exact_mod_cast hr
  unfold hitPairs
  apply Finset.mem_filter.mpr
  refine ⟨?_,hb.2.2.1,hb.2.2.2.1,hrI⟩
  exact Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨hb.1,hb.2.1⟩,
    Finset.mem_range.mpr (by omega)⟩

/-- Exact cardinal representation of a parent mass when every fine
word has at most one hit. -/
theorem BD_prefix_mass_card {h m Q c : ℕ} (hh : h ≤ m)
    (w : Word h) (hQ : 0 < Q) (hscale : 8*c*Q^2 < 3^m) :
    prefixMass hh (hitMultiplicity Q c) w =
      ((extensions hh w).filter (fun a => 0 < hitMultiplicity Q c a)).card := by
  classical
  unfold prefixMass
  have he (a : Word m) : hitMultiplicity Q c a =
      if 0 < hitMultiplicity Q c a then 1 else 0 := by
    rcases BD_hit_multiplicity_binary a hQ hscale with h | h <;> simp [h]
  calc
    _ = ∑ a ∈ extensions hh w, if 0 < hitMultiplicity Q c a then 1 else 0 :=
      Finset.sum_congr rfl (fun a _ => he a)
    _ = _ := by rw [← Finset.sum_filter]; simp

/-- Uniform local packing at any parent depth already finer than the
Farey separation scale. All surviving fine words share one rational
value, and each anchor lies in an interval of length 2c*3^-m. -/
theorem BD_coarse_prefix_cap {h m Q c : ℕ} (hh : h ≤ m)
    (w : Word h) (hQ : 0 < Q) (hscale : 8*(c+1)*Q^2 < 3^h) :
    prefixMass hh (hitMultiplicity Q c) w ≤ 2*c+2 := by
  classical
  have hpow : 3^h ≤ 3^m := Nat.pow_le_pow_right (by norm_num) hh
  have hfine : 8*c*Q^2 < 3^m := by
    calc
      _ ≤ 8*(c+1)*Q^2 := by gcongr; omega
      _ < 3^h := hscale
      _ ≤ _ := hpow
  let A := (extensions hh w).filter (fun a => 0 < hitMultiplicity Q c a)
  rw [BD_prefix_mass_card hh w hQ hfine]
  change A.card ≤ _
  rcases A.eq_empty_or_nonempty with hA | hA
  · simp [hA]
  · obtain ⟨a0,ha0⟩ := hA
    have ha0' := Finset.mem_filter.mp ha0
    obtain ⟨qp0,hqp0⟩ := Finset.card_pos.mp ha0'.2
    have hproj0 := BD_hit_projects_coarse hh a0 hQ hqp0
    rw [(BD_mem_extensions hh w a0).mp ha0'.1] at hproj0
    let x := (qp0.2:ℝ)/(qp0.1:ℝ)
    let e := (c:ℝ)*cylinderRadius m
    have he0 : 0 ≤ e := mul_nonneg (Nat.cast_nonneg c) (BD_cylinderRadius_pos m).le
    have hsub : A ⊆ meetingWords m (x-e) (x+e) := by
      intro a ha
      have ha' := Finset.mem_filter.mp ha
      obtain ⟨qp,hqp⟩ := Finset.card_pos.mp ha'.2
      have hproj := BD_hit_projects_coarse hh a hQ hqp
      rw [(BD_mem_extensions hh w a).mp ha'.1] at hproj
      have heq : qp = qp0 := BD_hit_pair_unique w hQ hscale hproj hproj0
      subst qp
      have hnear := BD_hit_near_anchor a hQ hqp
      have hx : |cylinderAnchor a-x| ≤ e := hnear
      have hxI : cylinderAnchor a ∈ Set.Icc (x-e) (x+e) := by
        exact ⟨by linarith [(abs_le.mp hx).1],by linarith [(abs_le.mp hx).2]⟩
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,cylinderAnchor a,?_,hxI⟩
      exact ⟨le_rfl,le_add_of_nonneg_right (BD_cylinderRadius_pos m).le⟩
    have hcard := Finset.card_le_card hsub
    have hcardR : (A.card:ℝ) ≤ ((meetingWords m (x-e) (x+e)).card:ℝ) := by exact_mod_cast hcard
    have hspan := BD_meetingWords_card m (x-e) (x+e) (by linarith)
    have hden := BD_radius_mul_denominator m
    have hscaled := congrArg (fun z : ℝ => 2*(c:ℝ)*z) hden
    have hbound : ((meetingWords m (x-e) (x+e)).card:ℝ) ≤ (2:ℝ)*c+2 := by
      dsimp [e] at hspan
      nlinarith only [hspan,hscaled]
    exact_mod_cast hcardR.trans hbound

/-- Global finite coarse-shell bound. This supplies a certified
Farey packing baseline, not the stronger conjectural arithmetic exponent. -/
theorem BD_global_coarse_cap {h m Q c : ℕ} (hh : h ≤ m)
    (hQ : 0 < Q) (hscale : 8*(c+1)*Q^2 < 3^h) :
    (∑ a : Word m, hitMultiplicity Q c a) ≤ (2*c+2)*2^h := by
  classical
  let root : Word 0 := fun i => Fin.elim0 i
  have hre (k : ℕ) : extensions (Nat.zero_le k) root = Finset.univ := by
    ext a
    simp only [BD_mem_extensions,Finset.mem_univ,iff_true]
    funext i
    exact Fin.elim0 i
  have hp := BD_prefix_partition (Nat.zero_le h) hh (hitMultiplicity Q c) root
  have he : (∑ a : Word m, hitMultiplicity Q c a) =
      ∑ w : Word h, prefixMass hh (hitMultiplicity Q c) w := by
    simpa only [prefixMass, hre] using hp
  rw [he]
  calc
    _ ≤ ∑ _w : Word h, (2*c+2) :=
      Finset.sum_le_sum (fun w _ => BD_coarse_prefix_cap hh w hQ hscale)
    _ = _ := by simp [Word,mul_comm]

#print axioms BD_hit_projects_coarse
#print axioms BD_coarse_prefix_cap
#print axioms BD_global_coarse_cap

end
end BugeaudDurand.CoarsePacking
