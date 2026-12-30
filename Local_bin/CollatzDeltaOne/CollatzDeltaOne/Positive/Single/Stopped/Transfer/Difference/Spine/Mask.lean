import CollatzDeltaOne.Positive.Single.Stopped.Transfer.Spine.Projection

/-!
The projection in NC113, for the full group of shifts in any additive
subgroup of the cyclic residue space. The mass of a sum of independent
residues is the cyclic convolution of their masses. Only characters
which are nontrivial on the subgroup need a primitive decay estimate.
-/
noncomputable section
namespace CollatzDeltaOne.Positive.Single.Steering
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1600000

section Cyclic
variable {m : ℕ} [NeZero m]

def subgroupMean (S : AddSubgroup (Fin m)) (f : Fin m → ℝ) (z : Fin m) : ℝ :=
  (Fintype.card S : ℝ)⁻¹ * ∑ u : S, f (z - (u : Fin m))

def mask (S : AddSubgroup (Fin m)) (f : Fin m → ℝ) (z : Fin m) : ℝ :=
  f z - subgroupMean S f z

def passes (S : AddSubgroup (Fin m)) (χ : AddChar (Fin m) ℂ) : Prop :=
  χ.compAddMonoidHom S.subtype ≠ 0

theorem passes_iff (S : AddSubgroup (Fin m)) (χ : AddChar (Fin m) ℂ) :
    passes S χ ↔ ∃ u : S, χ (u : Fin m) ≠ 1 := by
  unfold passes
  rw [AddChar.ne_zero_iff]
  <;> rfl

theorem subgroupMean_fixed (S : AddSubgroup (Fin m)) (f : Fin m → ℝ)
    (z : Fin m) (u : S) :
    subgroupMean S f (z-(u:Fin m)) = subgroupMean S f z := by
  unfold subgroupMean
  refine congrArg (fun r : ℝ => (Fintype.card S : ℝ)⁻¹ * r) ?_
  refine Fintype.sum_equiv (Equiv.addLeft u) _ _ ?_
  intro y
  change f (z-(u:Fin m)-(y:Fin m)) = f (z-((u:Fin m)+(y:Fin m)))
  exact congrArg f (by abel)

theorem subgroupMean_idem (S : AddSubgroup (Fin m)) (f : Fin m → ℝ) (z : Fin m) :
    subgroupMean S (subgroupMean S f) z = subgroupMean S f z := by
  have hs : (Fintype.card S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  change (Fintype.card S : ℝ)⁻¹ * (∑ u : S, subgroupMean S f (z - (u:Fin m))) = _
  simp_rw [subgroupMean_fixed]
  rw [sum_const,card_univ,nsmul_eq_mul,← mul_assoc,inv_mul_cancel₀ hs,one_mul]

theorem mask_idem (S : AddSubgroup (Fin m)) (f : Fin m → ℝ) (z : Fin m) :
    mask S (mask S f) z = mask S f z := by
  have h : subgroupMean S (mask S f) z = subgroupMean S f z -
      subgroupMean S (subgroupMean S f) z := by
    simp only [mask, subgroupMean, sum_sub_distrib, mul_sub]
  change mask S f z - subgroupMean S (mask S f) z = _
  rw [h,subgroupMean_idem,sub_self,sub_zero]

def cyclicMass (a b : Fin m → ℝ) (z : Fin m) : ℝ :=
  ∑ y, a y * b (z-y)

/-- α and β are masses. Multiplication by m gives the density relative
to the uniform probability on the m residues. -/
def lawDensity {k : ℕ} (α β : Fin k → Fin m → ℝ) (z : Fin m) : ℝ :=
  (m:ℝ) * ∑ b, cyclicMass (α b) (β b) z

private theorem spectrum_sum {ι : Type} [Fintype ι] (f : ι → Fin m → ℝ)
    (χ : AddChar (Fin m) ℂ) :
    spectrum (fun z => ∑ i, f i z) χ = ∑ i, spectrum (f i) χ := by
  unfold spectrum
  simp only [Complex.ofReal_sum, sum_mul]
  rw [sum_comm]

private theorem spectrum_scale (c : ℝ) (f : Fin m → ℝ) (χ : AddChar (Fin m) ℂ) :
    spectrum (fun z => c * f z) χ = (c:ℂ) * spectrum f χ := by
  unfold spectrum
  rw [mul_sum]
  refine sum_congr rfl ?_
  intro z _
  rw [Complex.ofReal_mul,mul_assoc]

private theorem spectrum_shift (f : Fin m → ℝ) (y : Fin m) (χ : AddChar (Fin m) ℂ) :
    spectrum (fun z => f (z-y)) χ = χ y * spectrum f χ := by
  unfold spectrum
  rw [mul_sum]
  symm
  refine Fintype.sum_equiv (Equiv.addRight y) _ _ ?_
  intro z
  change χ y * ((f z:ℂ) * χ z) = (f (z+y-y):ℂ) * χ (z+y)
  rw [add_sub_cancel_right,AddChar.map_add_eq_mul]
  ring

theorem spectrum_cyclicMass (a b : Fin m → ℝ) (χ : AddChar (Fin m) ℂ) :
    spectrum (cyclicMass a b) χ = spectrum a χ * spectrum b χ := by
  change spectrum (fun z => ∑ y, a y * b (z-y)) χ = _
  rw [spectrum_sum (fun y z => a y * b (z-y))]
  change _ = (∑ y, (a y:ℂ) * χ y) * spectrum b χ
  rw [sum_mul]
  refine sum_congr rfl ?_
  intro y _
  rw [spectrum_scale (a y) (fun z => b (z-y)), spectrum_shift, mul_assoc]

theorem spectrum_lawDensity {k : ℕ} (α β : Fin k → Fin m → ℝ)
    (χ : AddChar (Fin m) ℂ) :
    spectrum (lawDensity α β) χ / (m:ℂ) =
      ∑ b, spectrum (α b) χ * spectrum (β b) χ := by
  have hm : (m:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  change spectrum (fun z => (m:ℝ) * ∑ b, cyclicMass (α b) (β b) z) χ / (m:ℂ) = _
  rw [spectrum_scale, Complex.ofReal_natCast, mul_div_cancel_left₀ _ hm,
    spectrum_sum (fun b => cyclicMass (α b) (β b))]
  exact sum_congr rfl fun b _ => spectrum_cyclicMass _ _ _

private theorem spectrum_mask (S : AddSubgroup (Fin m)) (f : Fin m → ℝ)
    (χ : AddChar (Fin m) ℂ) :
    spectrum (mask S f) χ = spectrum f χ - (Fintype.card S : ℂ)⁻¹ *
      ((∑ u : S, (χ.compAddMonoidHom S.subtype) u) * spectrum f χ) := by
  have he : spectrum (mask S f) χ = spectrum f χ - spectrum (subgroupMean S f) χ := by
    simp only [spectrum, mask, Complex.ofReal_sub, sub_mul, sum_sub_distrib]
  rw [he]
  change spectrum f χ - spectrum (fun z => (Fintype.card S : ℝ)⁻¹ *
    ∑ u : S, f (z - (u : Fin m))) χ = _
  rw [spectrum_scale, Complex.ofReal_inv, Complex.ofReal_natCast,
    spectrum_sum (fun (u : S) z => f (z - (u : Fin m))), sum_mul]
  simp_rw [spectrum_shift]
  <;> rfl

theorem mask_retains (S : AddSubgroup (Fin m)) (f : Fin m → ℝ)
    (χ : AddChar (Fin m) ℂ) (h : passes S χ) : spectrum (mask S f) χ = spectrum f χ := by
  have hz : (∑ u : S, (χ.compAddMonoidHom S.subtype) u) = 0 :=
    AddChar.sum_eq_zero_iff_ne_zero.mpr h
  rw [spectrum_mask,hz,zero_mul,mul_zero,sub_zero]

theorem mask_discards (S : AddSubgroup (Fin m)) (f : Fin m → ℝ)
    (χ : AddChar (Fin m) ℂ) (h : ¬passes S χ) : spectrum (mask S f) χ = 0 := by
  have hz : χ.compAddMonoidHom S.subtype = 0 := not_not.mp h
  have hs : (Fintype.card S : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hc : (∑ u : S, (χ.compAddMonoidHom S.subtype) u) = (Fintype.card S : ℂ) := by
    rw [hz]
    simp
  rw [spectrum_mask,hc,← mul_assoc,inv_mul_cancel₀ hs,one_mul,sub_self]

theorem weighted_of_mask {k s : ℕ} {x : ℝ} (S : AddSubgroup (Fin m))
    (w : Fin k → ℝ) (α β : Fin k → Fin m → ℝ)
    (hs : (s:ℝ) ≤ 164/1000 * Real.exp x)
    (hw : ∀ b, 0 < w b) (hi : (∑ b, 1 / w b) ≤ 1 + Real.pi * Real.sqrt s)
    (ha : AtomBounds (Reserve.a x) w α)
    (hdec : ∀ χ, passes S χ → ∀ b, ‖spectrum (β b) χ‖ ≤ Real.exp (-Reserve.a x)) :
    WeightedProjection x (mask S (lawDensity α β)) := by
  refine ⟨k,s,w,α,passes S,fun b => spectrum (β b),hs,hw,hi,ha,?_,?_,hdec⟩
  · exact mask_discards S _
  · intro χ hχ
    rw [mask_retains S _ χ hχ]
    exact spectrum_lawDensity α β χ

private theorem total_subgroupMean (S : AddSubgroup (Fin m)) (f : Fin m → ℝ) :
    (∑ z, subgroupMean S f z) = ∑ z, f z := by
  have he (u : S) : (∑ z, f (z-(u:Fin m))) = ∑ z, f z := by
    symm
    refine Fintype.sum_equiv (Equiv.addRight (u:Fin m)) _ _ ?_
    intro z
    change f z = f (z+(u:Fin m)-(u:Fin m))
    rw [add_sub_cancel_right]
  have hs : (Fintype.card S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  unfold subgroupMean
  rw [← mul_sum,sum_comm]
  simp_rw [he]
  rw [sum_const,card_univ,nsmul_eq_mul,← mul_assoc,inv_mul_cancel₀ hs,one_mul]

theorem mask_add (S : AddSubgroup (Fin m)) (f g : Fin m → ℝ) (z : Fin m) :
    mask S (fun y => f y + g y) z = mask S f z + mask S g z := by
  simp only [mask, subgroupMean, sum_add_distrib, mul_add]
  ring

theorem mask_l1 (S : AddSubgroup (Fin m)) {f : Fin m → ℝ} (hf : ∀ z, 0 ≤ f z) :
    residueMean (fun z => |mask S f z|) ≤ 2 * residueMean f := by
  have point (z : Fin m) : |mask S f z| ≤ f z + subgroupMean S f z := by
    have hu : 0 ≤ subgroupMean S f z := mul_nonneg
      (inv_nonneg.mpr (Nat.cast_nonneg _)) (sum_nonneg fun _ _ => hf _)
    rw [mask,sub_eq_add_neg]
    simpa only [abs_neg, abs_of_nonneg (hf z), abs_of_nonneg hu] using
      abs_add_le (f z) (-subgroupMean S f z)
  unfold residueMean
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine (sum_le_sum (fun z _ => point z)).trans ?_
  rw [sum_add_distrib,total_subgroupMean,two_mul]

theorem removed_of_mask {x : ℝ} (S : AddSubgroup (Fin m)) {f : Fin m → ℝ}
    (hf : ∀ z, 0 ≤ f z)
    (hvol : residueMean f ≤ 6 * Real.exp (-9 * Reserve.a x / 2)) :
    residueMean (fun z => |mask S f z|) ≤ removedCost x := by
  refine (mask_l1 S hf).trans ?_
  unfold removedCost
  linarith only [hvol]

end Cyclic

/-- For each retained length i, the suffix law splits into a mixture
of cyclic convolutions and a nonnegative discarded density F i. The
pairing is with the single projection of their sum, before separating
the good and discarded terms. -/
def MaskedPairingAt (m : ℕ) [NeZero m] (x v d : ℝ) : Prop :=
  ∃ (n k s : ℕ) (S : AddSubgroup (Fin m)) (w : Fin k → ℝ)
    (W F : Fin n → Fin m → ℝ) (α β : Fin n → Fin k → Fin m → ℝ),
    (n : ℝ) ≤ 490 * Real.sqrt x * Real.exp (x/2) ∧
    (∀ i z, 0 ≤ W i z ∧ W i z ≤ 8) ∧
    (∑ i, residueMean (W i)) ≤ 1001/1000 * v ∧
    (s:ℝ) ≤ 164/1000 * Real.exp x ∧
    (∀ b, 0 < w b) ∧
    (∑ b, 1 / w b) ≤ 1 + Real.pi * Real.sqrt s ∧
    (∀ i, AtomBounds (Reserve.a x) w (α i)) ∧
    (∀ i χ, passes S χ → ∀ b, ‖spectrum (β i b) χ‖ ≤ Real.exp (-Reserve.a x)) ∧
    (∀ i z, 0 ≤ F i z) ∧
    (∀ i, residueMean (F i) ≤ 6 * Real.exp (-9 * Reserve.a x / 2)) ∧
    |d - ∑ i, residueMean (fun z => W i z *
      mask S (fun y => lawDensity (α i) (β i) y + F i y) z)| ≤ 4 * Real.exp (-5*x)

def MaskedPairingBounds (g : ℕ → ℝ) : Prop :=
  ∀ r t : ℕ, Real.exp shifted ≤ (r : ℝ) → r ≤ t → 100*t ≤ 101*r →
    ∃ (m : ℕ) (hm : 0 < m), @MaskedPairingAt m ⟨hm.ne'⟩
      (Real.log r) (g (805*r/1000)) (g t-g r)

theorem fourier_of_masked {g : ℕ → ℝ} (h : MaskedPairingBounds g) :
    FourierPairingBounds g := by
  intro r t hr hrt ht
  obtain ⟨m,hm,hdata⟩ := h r t hr hrt ht
  letI : NeZero m := ⟨hm.ne'⟩
  obtain ⟨n,k,s,S,w,W,F,α,β,hn,hW,hv,hs,hw,hi,ha,hdec,hf,hvol,hd⟩ := hdata
  refine ⟨n,m,hm,W,fun i => mask S (lawDensity (α i) (β i)),fun i => mask S (F i),
    hn,hW,hv,?_,?_,?_⟩
  · intro i
    exact weighted_of_mask S w (α i) (β i) hs hw hi (ha i) (hdec i)
  · intro i
    exact removed_of_mask S (hf i) (hvol i)
  · simp only [mask_add] at hd
    exact hd

end CollatzDeltaOne.Positive.Single.Steering
end
