import BUGEAUD_DURAND.SparseMaskPrelean
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Data.Rat.Lemmas

/-! Exact reduced rational witnesses for the sparse ternary mask.
Truncation denominator may shrink after reduction; this can only
improve the approximation inequality. Source-only PreLean. -/
namespace BugeaudDurand.IntrinsicSupport

open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology BigOperators
open BugeaudDurand.Prefix BugeaudDurand.Cover BugeaudDurand.IntrinsicMeasure
open BugeaudDurand.SparseMask BugeaudDurand.UniformGrid BugeaudDurand.Frostman
open BugeaudDurand.LowerSupport

noncomputable section

variable {T a : ℝ} (B : SparseBlocks T a)

def truncRat (z : Bits) (j : ℕ) : ℚ :=
  Rat.divInt (ternaryNumerator (maskedPrefix (freeMask B) z (start B j)) : ℤ)
    ((3 : ℤ)^(start B j))

theorem BD_truncRat_cast (z : Bits) (j : ℕ) :
    (truncRat B z j : ℝ) = cylinderAnchor (maskedPrefix (freeMask B) z (start B j)) := by
  unfold truncRat cylinderAnchor
  rw [Rat.cast_divInt_of_ne_zero _ (by push_cast; positivity)]
  push_cast <;> rfl

theorem BD_truncRat_den_le (z : Bits) (j : ℕ) :
    (truncRat B z j).den ≤ 3^(start B j) := by
  have hd := Rat.den_dvd
    (ternaryNumerator (maskedPrefix (freeMask B) z (start B j)) : ℤ)
    ((3 : ℤ)^(start B j))
  change ((truncRat B z j).den : ℤ) ∣ (3:ℤ)^(start B j) at hd
  have he := Int.le_of_dvd (by positivity : 0 < (3:ℤ)^(start B j)) hd
  exact_mod_cast he

theorem BD_forced_digit_zero (z : Bits) (j i : ℕ)
    (hl : start B j ≤ i) (hu : i < B.E (j+1)) :
    maskedDigits (freeMask B) z i = 0 := by
  simp [maskedDigits,BD_forced_block B j i hl hu]

/-- Every intervening ternary term is zero, so the two partial sums
at start and end of the forced block are exactly equal. -/
theorem BD_truncation_prefix_eq (z : Bits) (j : ℕ) :
    (∑ i ∈ Finset.range (start B j), Real.ofDigitsTerm (maskedDigits (freeMask B) z) i) =
    ∑ i ∈ Finset.range (B.E (j+1)), Real.ofDigitsTerm (maskedDigits (freeMask B) z) i := by
  apply Finset.sum_subset
  · intro i hi
    exact Finset.mem_range.mpr ((Finset.mem_range.mp hi).trans (BD_start_before_next B j))
  · intro i hi hn
    have hu := Finset.mem_range.mp hi
    have hl : start B j ≤ i := Nat.le_of_not_gt (fun hh => hn (Finset.mem_range.mpr hh))
    simp [Real.ofDigitsTerm,BD_forced_digit_zero B z j i hl hu]

theorem BD_truncation_error (z : Bits) (j : ℕ) :
    |maskedValue (freeMask B) z - (truncRat B z j : ℝ)| ≤
      cylinderRadius (B.E (j+1)) := by
  rw [BD_truncRat_cast]
  have he := BD_truncation_prefix_eq B z j
  rw [BD_digit_prefix_sum _ (BD_masked_allowed (freeMask B) z) (start B j)] at he
  change cylinderAnchor (maskedPrefix (freeMask B) z (start B j)) = _ at he
  unfold maskedValue
  rw [Real.ofDigits_eq_sum_add_ofDigits (maskedDigits (freeMask B) z) (B.E (j+1)), ← he]
  have h0 := Real.ofDigits_nonneg
    (fun i : ℕ => maskedDigits (freeMask B) z (i+B.E (j+1)))
  have h1 := Real.ofDigits_le_one
    (fun i : ℕ => maskedDigits (freeMask B) z (i+B.E (j+1)))
  have hr := BD_cylinderRadius_pos (B.E (j+1))
  have hmul := mul_nonneg hr.le h0
  have hle := mul_le_mul_of_nonneg_left h1 hr.le
  change |cylinderAnchor (maskedPrefix (freeMask B) z (start B j)) +
      cylinderRadius (B.E (j+1)) * Real.ofDigits
        (fun i : ℕ => maskedDigits (freeMask B) z (i+B.E (j+1))) -
      cylinderAnchor (maskedPrefix (freeMask B) z (start B j))| ≤ _
  have hcancel (x y : ℝ) : x+y-x = y := by ring
  rw [hcancel, abs_of_nonneg hmul]
  simpa only [mul_one] using hle

theorem BD_truncation_scale (t : ℝ) (hTt : t < T) (j : ℕ) :
    cylinderRadius (B.E (j+1)) < ((3:ℝ)^(start B j))^(-t) := by
  have hn : (0:ℝ) < (start B j:ℝ) := by
    exact_mod_cast (Nat.zero_le (B.E j)).trans_lt (BD_start_after_end B j)
  have he := BD_block_exponent B j
  have hm := mul_lt_mul_of_pos_right hTt hn
  calc
    _ = (3:ℝ)^(-(B.E (j+1):ℝ)) := by
      rw [Real.rpow_neg (by norm_num : (0:ℝ)≤3),Real.rpow_natCast,cylinderRadius]
    _ < (3:ℝ)^((start B j:ℝ)*(-t)) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by nlinarith only [he,hm])
    _ = _ := by rw [Real.rpow_mul (by norm_num : (0:ℝ)≤3), Real.rpow_natCast]

def truncWitness (z : Bits) (j : ℕ) : ℤ × ℤ :=
  ((truncRat B z j).num,(truncRat B z j).den)

theorem BD_truncWitness_good (z : Bits) (t : ℝ) (ht : 0 < t) (hTt : t < T) (j : ℕ) :
    truncWitness B z j ∈ rationalWitnesses (maskedValue (freeMask B) z) t := by
  let q := truncRat B z j
  have hqN := q.pos
  have hqR : (0:ℝ) < (q.den:ℝ) := by exact_mod_cast hqN
  have hqle : (q.den:ℝ) ≤ (3:ℝ)^(start B j) := by
    exact_mod_cast BD_truncRat_den_le B z j
  have hpow := Real.rpow_le_rpow_of_nonpos hqR hqle (neg_nonpos.mpr ht.le)
  refine ⟨?_,?_,?_⟩
  · change (0:ℤ) < (q.den:ℤ)
    exact_mod_cast hqN
  · change Int.gcd q.num (q.den:ℤ) = 1
    simpa [Int.gcd,Nat.Coprime] using q.reduced
  · change |maskedValue (freeMask B) z - (q.num:ℝ)/((q.den:ℤ):ℝ)| <
      (((q.den:ℤ):ℝ))^(-t)
    rw [Int.cast_natCast, ← Rat.cast_def]
    exact ((BD_truncation_error B z j).trans_lt (BD_truncation_scale B t hTt j)).trans_le hpow

theorem BD_truncRat_tendsto (z : Bits) :
    Tendsto (fun j => (truncRat B z j : ℝ)) atTop (𝓝 (maskedValue (freeMask B) z)) := by
  have hge : ∀ j, j ≤ B.E j := by
    intro j
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih => exact Nat.succ_le_of_lt (ih.trans_lt ((BD_ends_strict B) (Nat.lt_succ_self j)))
  have he : Tendsto (fun j => B.E (j+1)) atTop atTop := by
    apply tendsto_atTop.2
    intro k
    filter_upwards [eventually_ge_atTop k] with j hj
    exact hj.trans ((Nat.le_succ j).trans (hge (j+1)))
  have hr := BD_radius_tends_zero.comp he
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero (fun _ => dist_nonneg) _ hr
  intro j
  rw [Real.dist_eq,abs_sub_comm]
  exact BD_truncation_error B z j

/-- No need to assume the reduced denominators are distinct:
if there were finitely many reduced witnesses, their finite rational
image would be closed and would contain the irrational limit. -/
theorem BD_truncation_infinite (z : Bits) (t : ℝ) (ht : 0 < t) (hTt : t < T)
    (hi : Irrational (maskedValue (freeMask B) z)) :
    (rationalWitnesses (maskedValue (freeMask B) z) t).Infinite := by
  let x := maskedValue (freeMask B) z
  let F := (fun pq : ℤ × ℤ => (pq.1:ℝ)/(pq.2:ℝ)) '' rationalWitnesses x t
  by_contra hn
  have hf : (rationalWitnesses x t).Finite := Classical.byContradiction hn
  have hF : F.Finite := hf.image _
  have hx : x ∈ F := hF.isClosed.mem_of_tendsto (BD_truncRat_tendsto B z)
    (Filter.Eventually.of_forall fun j => by
      refine ⟨truncWitness B z j,BD_truncWitness_good B z t ht hTt j,?_⟩
      change ((truncRat B z j).num:ℝ)/(((truncRat B z j).den:ℤ):ℝ) =
        (truncRat B z j:ℝ)
      rw [Int.cast_natCast,Rat.cast_def])
  obtain ⟨pq,hpq,hval⟩ := hx
  have hq : (pq.2:ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hpq.1)
  apply hi
  refine ⟨Rat.divInt pq.1 pq.2,?_⟩
  simpa only [Rat.cast_divInt_of_ne_zero _ hq] using hval

theorem BD_sparse_mem_approximationSet (z : Bits) (t : ℝ) (ht : 0 < t)
    (hTt : t < T) (hi : Irrational (maskedValue (freeMask B) z)) :
    maskedValue (freeMask B) z ∈ approximationSet t :=
  ⟨BD_masked_mem_cantor _ z,hi,BD_truncation_infinite B z t ht hTt hi⟩


/-- The probability of the approximation set is one: the only paths
not yet in it map into the rational null set. -/
theorem BD_sparse_approximation_mass_positive (s t : ℝ)
    (hs : 0 < s) (ht : 0 < t) (hTt : t < T)
    (hg : UniformGrid (maskedLaw (freeMask B)) s 0) :
    0 < maskedLaw (freeMask B) (approximationSet t) := by
  let ν := maskedLaw (freeMask B)
  let A := approximationSet t
  have hz : ν rationalRange = 0 := BD_masked_rational_null _ s hs 0 hg
  have hsub : maskedValue (freeMask B) ⁻¹' Aᶜ ⊆
      maskedValue (freeMask B) ⁻¹' rationalRange := by
    intro z hz'
    by_contra hn
    have hi : Irrational (maskedValue (freeMask B) z) := hn
    exact hz' (BD_sparse_mem_approximationSet B z t ht hTt hi)
  have hc : ν Aᶜ = 0 := by
    apply le_antisymm _ zero_le
    calc
      _ = bitLaw (maskedValue (freeMask B) ⁻¹' Aᶜ) := by
        rw [show ν = maskedLaw (freeMask B) from rfl,maskedLaw,
          Measure.map_apply (BD_measurable_maskedValue _) (BD_approximationSet_measurable t).compl]
      _ ≤ bitLaw (maskedValue (freeMask B) ⁻¹' rationalRange) := measure_mono hsub
      _ = ν rationalRange := by
        rw [show ν = maskedLaw (freeMask B) from rfl,maskedLaw,
          Measure.map_apply (BD_measurable_maskedValue _) BD_rationalRange_measurable]
      _ = 0 := hz
  have hle : (1:ENNReal) ≤ ν A := by
    calc
      _ = ν (A ∪ Aᶜ) := by rw [Set.union_compl_self]; exact measure_univ.symm
      _ ≤ ν A + ν Aᶜ := measure_union_le _ _
      _ = _ := by rw [hc,add_zero]
  exact zero_lt_one.trans_le hle

open OMA.S_bugeaud_durand_cantor_irrationality_exponents

/-- All positive exponents below delta/t are now obtained by the
deterministic sparse mask, with no arithmetic conjecture input. -/
theorem BD_intrinsic_lower (t s : ℝ) (ht : 1 < t) (hs : 0 < s)
    (hst : s < δ/t) : ENNReal.ofReal s ≤ dimH (approximationSet t) := by
  have hd := BD_delta_pos_lt_one
  have ht0 : 0 < t := by linarith
  have hst' : s*t < δ := (lt_div_iff₀ ht0).mp hst
  have hts : t < δ/s := (lt_div_iff₀ hs).mpr (by simpa [mul_comm] using hst')
  let T' : ℝ := (t+δ/s)/2
  have htT : t < T' := by dsimp [T']; linarith
  have hT1 : 1 < T' := ht.trans htT
  have hT0 : 0 < T' := by linarith
  have hTδ : T' < δ/s := by dsimp [T']; linarith
  have hsδT : s*T' < δ := by
    simpa [mul_comm] using (lt_div_iff₀ hs).mp hTδ
  have hx : s/δ < 1/T' := by
    apply (div_lt_div_iff₀ hd.1 hT0).mpr
    simpa using hsδT
  let a' : ℝ := (s/δ+1/T')/2
  have ha0 : 0 < a' := div_pos (add_pos (div_pos hs hd.1) (one_div_pos.mpr hT0)) (by norm_num)
  have has : s/δ < a' := by dsimp [a']; linarith
  have haT : a' < 1/T' := by dsimp [a']; linarith
  have haT' : a'*T' < 1 := (lt_div_iff₀ hT0).mp haT
  have ha1 : a' ≤ 1 := (haT.trans (by apply (div_lt_iff₀ hT0).mpr; simpa using hT1)).le
  have hs1 : s ≤ 1 := by
    have h := (div_lt_iff₀ ht0).mpr (by linarith [hd.2] : δ < 1*t)
    exact (hst.trans h).le
  let C := sparseBlocks T' a' hT1 ha0 haT'
  have hδeq : δ * Real.log 3 = Real.log 2 := by
    unfold δ
    exact div_mul_cancel₀ _ (ne_of_gt (Real.log_pos (by norm_num)))
  have hsda : s < a'*δ := (div_lt_iff₀ hd.1).mp has
  have hlog : s*Real.log 3 ≤ a'*Real.log 2 := by
    have h := mul_le_mul_of_nonneg_right hsda.le (Real.log_pos (by norm_num : (1:ℝ)<3)).le
    rw [mul_assoc,hδeq] at h
    exact h
  have hg := BD_sparse_uniform_grid C ha0.le ha1 s hlog
  have hp := BD_sparse_approximation_mass_positive C s t hs ht0 htT hg
  have hh := BD_uniform_grid_hausdorff_positive _ s hs hs1 0 hg _ hp
  let d : ℝ≥0 := ⟨s,hs.le⟩
  have hd' : Measure.hausdorffMeasure (d:ℝ) (approximationSet t) ≠ 0 := ne_of_gt hh
  have hdim := le_dimH_of_hausdorffMeasure_ne_zero (d := d) hd'
  rw [← ENNReal.ofReal_coe_nnreal] at hdim
  exact hdim

#print axioms BD_intrinsic_lower
#print axioms BD_truncation_error
#print axioms BD_truncWitness_good
#print axioms BD_truncation_infinite
#print axioms BD_sparse_mem_approximationSet

end
end BugeaudDurand.IntrinsicSupport
