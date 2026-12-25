import NOWHERE_DENSE_SPECTRAL_SET.AxisSpectrumFamily

/-! The 316 same-axis cross-spectrum differences have identical
Walsh coefficients on both carriers. This removes any need to
restrict carrier selection to the non-axis digits. -/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 30000
noncomputable section

namespace NowhereDenseSpectralNative

open scoped BigOperators
open Complex Polynomial

def axisEqualMask : ℕ := 8383012470526937499471922725183376364835817180149382227423844822446811239786497369324076016309403782143594564103993974326136070250535818432227301377316946659736956097714826761400108932786379209139618126660811056592035041280823688616089734339040929026852168309778360585921441640165665503938491777257445148920380524610010788983373174899351295030028703272201765930951145677858715585817308478991334630689089239417263613012652270353498396674891565348081871724390918523041325727314648283497234888094242812010091823836314578773049468715956495289263334161426954526313389191649096972982464186124874011778170914802389550357

theorem NDS_axis_equal_mask_mem :
    ∀ s t : Fin 6, s ≠ t → ∀ i j : Fin 24,
      (axisSpectrumCode s i)%2 = (axisSpectrumCode t j)%2 →
      axisEqualMask.testBit (Nat.xor (axisSpectrumCode s i) (axisSpectrumCode t j)) = true := by decide

theorem NDS_axis_equal_mask_hist :
    ∀ v : Fin 2048, axisEqualMask.testBit v.val = true → ∀ r : Fin 2,
      (Finset.univ.filter (fun k : Fin 24 =>
          gridExponent 2 (axisArow 0 k)
            (prefixDecode (binaryWord (d := 11) v.val)) (fun _ => 0) % 2 = r.val)).card =
      (Finset.univ.filter (fun k : Fin 24 =>
          gridExponent 2 (axisArow 1 k)
            (prefixDecode (binaryWord (d := 11) v.val)) (fun _ => 0) % 2 = r.val)).card := by decide

theorem NDS_axis_hist_count_index (u : Fin 2) (P : GridIndex 11 → Prop)
    [DecidablePred P] :
    ((axisCarrier u).filter P).card =
      (Finset.univ.filter (fun k : Fin 24 => P (axisArow u k))).card := by
  have he : (axisCarrier u).filter P =
      (Finset.univ.filter (fun k => P (axisArow u k))).image (axisArow u) := by
    ext a
    simp only [axisCarrier,Finset.mem_filter,Finset.mem_image,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨⟨k,rfl⟩,h⟩; exact ⟨k,h,rfl⟩
    · rintro ⟨k,h,rfl⟩; exact ⟨⟨k,rfl⟩,h⟩
  have hinj : Function.Injective (axisArow u) :=
    fun a b hh => NDS_axis_A_inj u a b hh
  rw [he,Finset.card_image_of_injOn hinj.injOn]

theorem NDS_axis_cross_hist_equal (s t : Fin 6) (hst : s ≠ t) (i j : Fin 24)
    (h : (axisSpectrumCode s i)%2 = (axisSpectrumCode t j)%2) (r : Fin 2) :
    ((axisCarrier 0).filter (fun a =>
        gridExponent 2 a (axisLrow s i) (axisLrow t j) % 2 = r.val)).card =
    ((axisCarrier 1).filter (fun a =>
        gridExponent 2 a (axisLrow s i) (axisLrow t j) % 2 = r.val)).card := by
  let x := axisSpectrumCode s i
  let y := axisSpectrumCode t j
  let v : Fin 2048 := ⟨Nat.xor x y, Nat.xor_lt_two_pow
    (n := 11) (NDS_axis_L_bounds s i) (NDS_axis_L_bounds t j)⟩
  rw [NDS_axis_hist_count_index,NDS_axis_hist_count_index]
  simp only [axisLrow,NDS_binary_gridExponent_xor]
  exact NDS_axis_equal_mask_hist v (NDS_axis_equal_mask_mem s t hst i j h) r

/-- At the primitive binary root, the polynomial mask depends
only on the two exact residue counts. -/
theorem NDS_binary_mask_eval_hist {d : ℕ} (A : Finset (GridIndex d)) (l l' : GridIndex d) :
    Polynomial.aeval (gridRoot 2) (gridMask 2 A l l') =
      ∑ r : Fin 2, ((A.filter (fun a =>
        gridExponent 2 a l l' % 2 = r.val)).card : ℂ) * (gridRoot 2)^r.val := by
  let z := gridRoot 2
  have hp : IsPrimitiveRoot z 2 := Complex.isPrimitiveRoot_exp 2 (by decide)
  let f (a : GridIndex d) : Fin 2 :=
    ⟨gridExponent 2 a l l' % 2,Nat.mod_lt _ (by decide)⟩
  have hmod (a : GridIndex d) : z ^ gridExponent 2 a l l' = z ^ (f a).val := by
    change z ^ gridExponent 2 a l l' = z ^ (gridExponent 2 a l l' % 2)
    conv_lhs => rw [← Nat.mod_add_div (gridExponent 2 a l l') 2]
    rw [pow_add,pow_mul,hp.pow_eq_one,one_pow,mul_one]
  have hfiber (r : Fin 2) :
      A.filter (fun a => f a = r) =
        A.filter (fun a => gridExponent 2 a l l' % 2 = r.val) := by
    ext a
    simp [Finset.mem_filter,f,Fin.ext_iff]
  change Polynomial.aeval z (gridMask 2 A l l') = _
  unfold gridMask
  rw [map_sum]
  simp only [map_pow,Polynomial.aeval_X,hmod]
  rw [← Finset.sum_fiberwise_of_maps_to (g := f)
    (fun _ _ => Finset.mem_univ _)]
  apply Finset.sum_congr rfl
  intro r _
  calc
      _ = ∑ _a ∈ A.filter (fun a => f a = r), z^r.val := by
        apply Finset.sum_congr rfl
        intro a ha
        rw [(Finset.mem_filter.mp ha).2]
      _ = _ := by simp [hfiber r,nsmul_eq_mul,z]

/-- Same first bit and different selected spectra: the inner Fourier
coefficient is exactly the same for either finite carrier. -/
theorem NDS_axis_cross_equal (s t : Fin 6) (hst : s ≠ t)
    (l l' : GridIndex 11) (hl : l ∈ axisSpectrum s) (hl' : l' ∈ axisSpectrum t)
    (hbit : l 0 = l' 0) :
    (∑ a ∈ axisCarrier 0, exponentialCharacter
        (fun i => ((l i : ℝ)-(l' i : ℝ))/2) (fun i => (a i : ℝ))) =
    ∑ a ∈ axisCarrier 1, exponentialCharacter
        (fun i => ((l i : ℝ)-(l' i : ℝ))/2) (fun i => (a i : ℝ)) := by
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hl
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hl'
  have h : (axisSpectrumCode s i)%2 = (axisSpectrumCode t j)%2 := by
    simpa [axisLrow,prefixDecode,binaryWord] using hbit
  have he : Polynomial.aeval (gridRoot 2) (gridMask 2 (axisCarrier 0) (axisLrow s i) (axisLrow t j)) =
      Polynomial.aeval (gridRoot 2) (gridMask 2 (axisCarrier 1) (axisLrow s i) (axisLrow t j)) := by
    rw [NDS_binary_mask_eval_hist,NDS_binary_mask_eval_hist]
    apply Finset.sum_congr rfl
    intro r _
    rw [NDS_axis_cross_hist_equal s t hst i j h r]
  have hh (k : Fin 11) : axisLrow t j k < 2 :=
    (binaryWord (d := 11) (axisSpectrumCode t j) k).isLt
  rw [NDS_gridMask_aeval 2 (by decide) _ _ _ hh,
    NDS_gridMask_aeval 2 (by decide) _ _ _ hh] at he
  exact he

#print axioms NDS_axis_cross_hist_equal
#print axioms NDS_binary_mask_eval_hist
#print axioms NDS_axis_cross_equal

end NowhereDenseSpectralNative
