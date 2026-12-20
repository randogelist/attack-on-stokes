import AttackOnTPC.RHTPC.Spine.MellinPacket

/-!
# Uniform tail bound for every shifted logarithmic order

Scaling the packet from b to u = b - t - 4 leaves two spare powers
of n after paying the elementary n² cost of the negative discrepancy.
The series of inverse squares replaces a parameter-dependent integral.
-/
set_option autoImplicit false
noncomputable section
open Filter

namespace AttackOnTPC.RHTPC

private theorem packet_rescale {n : ℕ} (hn : 0 < n) (t m : ℕ) {u : ℝ} (hu : 0 < u) :
    (n : ℝ)^2 * logPacket (u + t + 4) m n =
      ((u + t + 4) / u)^m * (n : ℝ)^(-(t : ℝ)) * (n : ℝ)^(-(2:ℝ)) *
        logPacket u m n := by
  have hp : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  unfold logPacket
  rw [Real.rpow_add hp (u+t) 4, Real.rpow_add hp u t,
    Real.rpow_neg hp.le (t : ℝ), Real.rpow_neg hp.le 2, Real.rpow_ofNat, Real.rpow_ofNat,
    mul_pow, mul_pow, div_pow]
  field_simp <;> ring

private theorem packet_tail_term {X n m k : ℕ} (hx : 2 ≤ X) (hn : X < n) (hm : m ≤ k)
    (t : ℕ) {u : ℝ} (hu : 0 < u) :
    max 0 (-U n) * logPacket (u + t + 4) m n ≤
      (((u + t + 4) / u)^k * (X : ℝ)^(-(t : ℝ))) * (n : ℝ)^(-(2:ℝ)) := by
  have h2 := hx.trans hn.le
  have hb : 0 < u + (t : ℝ) + 4 := by positivity
  have hr : 1 ≤ (u + t + 4) / u := (one_le_div hu).2 (by linarith)
  have he := Real.rpow_le_rpow_of_nonpos
    (Nat.cast_pos.mpr (by omega : 0 < X) : (0:ℝ) < X)
    (Nat.cast_le.mpr hn.le) (neg_nonpos.mpr (Nat.cast_nonneg (α := ℝ) t))
  refine (mul_le_mul_of_nonneg_right (negative_U_le n) (logPacket_bounds hb m h2).1).trans ?_
  rw [packet_rescale (by omega) t m hu]
  refine (mul_le_of_le_one_right (by positivity) (logPacket_bounds hu m h2).2).trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (pow_le_pow_right₀ hr hm) he (by positivity) (by positivity))
    (by positivity)

def packetZ : ℝ := ∑' n : ℕ, (n : ℝ)^(-(2:ℝ))

private theorem packetZ_nonneg : 0 ≤ packetZ :=
  tsum_nonneg (fun _ => by positivity)

theorem packetGap_cutoff {X Y m k : ℕ} (hx : 2 ≤ X) (hy : X ≤ Y) (hm : m ≤ k)
    (t : ℕ) {u : ℝ} (hu : 0 < u) (τ : ℝ) :
    packetGap (u + t + 4) τ m Y ≤
      2 * (deficit X + (((u + t + 4) / u)^k * (X : ℝ)^(-(t : ℝ))) * packetZ) := by
  have hb : 0 < u + (t : ℝ) + 4 := by positivity
  have hd : Disjoint (Finset.Icc 2 X) (Finset.Ioc X Y) :=
    Finset.disjoint_left.mpr fun _ h h' =>
      (not_lt_of_ge (Finset.mem_Icc.mp h).2) (Finset.mem_Ioc.mp h').1
  have he : Finset.Icc 2 Y = Finset.Icc 2 X ∪ Finset.Ioc X Y := by
    ext n
    simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
    omega
  refine (packetGap_le hb τ m Y).trans ?_
  rw [he, Finset.sum_union hd]
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by norm_num)
  · exact Finset.sum_le_sum fun n hn =>
      mul_le_of_le_one_right (le_max_left _ _) (logPacket_bounds hb m (Finset.mem_Icc.mp hn).1).2
  · have hs : Summable (fun n : ℕ => (n : ℝ)^(-(2:ℝ))) :=
      Real.summable_nat_rpow.mpr (by norm_num)
    refine (Finset.sum_le_sum (fun n hn =>
      packet_tail_term hx (Finset.mem_Ioc.mp hn).1 hm t hu)).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hs.sum_le_tsum _ (fun n _ => by positivity)) (by positivity)

private theorem packet_ratio {A R Z W T : ℝ} {k : ℕ}
    (hA : 0 < A) (hr : 0 < R) (hz : 0 ≤ Z) (hw : 0 ≤ W) (ht : 0 ≤ T)
    (h : A^k ≤ 2 * (W + R^k * T * Z)) :
    1 ≤ 2 * (1 + Z) * ((k:ℝ) + 1) * ((1/2:ℝ)^k + T * (R/A)^k + (A^k)⁻¹ * W) := by
  let L := T * (R/A)^k
  let V := (A^k)⁻¹ * W
  have hl : 0 ≤ L := by unfold L; positivity
  have hv : 0 ≤ V := by unfold V; positivity
  have hi : 1 ≤ 2 * (V + L * Z) := by
    have hh := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr (pow_pos hA k).le)
    rw [inv_mul_cancel₀ (pow_pos hA k).ne'] at hh
    refine hh.trans_eq ?_
    unfold L V
    rw [div_pow, div_eq_mul_inv]
    ring
  calc
    _ ≤ 2 * (1 + Z) * (L + V) := by
      linarith only [hi, hl, mul_nonneg hz hv]
    _ ≤ _ := by
      have hh : 2 * (1 + Z) ≤ 2 * (1 + Z) * ((k:ℝ) + 1) :=
        le_mul_of_one_le_right (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) k])
      exact mul_le_mul hh (add_le_add (le_add_of_nonneg_left (by positivity)) le_rfl)
        (add_nonneg hl hv) (by positivity)

theorem deficitRatio_of_packetGap (hg : MellinPacketGap) : DeficitRatio := by
  intro hf
  obtain ⟨t,u,c,A,τ,ht,hu,hc,hA,ha,hr,hgap⟩ := hg hf
  let R := (u + t + 4) / u
  have hR : 0 < R := by unfold R; positivity
  have hz := packetZ_nonneg
  refine ⟨t,c,A,1/2,R/A,2 * (1 + packetZ),ht,hc,hA,by norm_num,by norm_num,
    by positivity,by positivity,ha,hr,?_⟩
  have hs : Tendsto (fun X : ℕ => c * Real.log (X : ℝ)) atTop atTop :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hc
  obtain ⟨K,hK⟩ := eventually_atTop.1 hgap
  filter_upwards [eventually_ge_atTop (2:ℕ), hs.eventually (eventually_ge_atTop (K:ℝ))]
    with X hx hk
  let k := ⌊c * Real.log (X : ℝ)⌋₊
  obtain ⟨m,hm,hY⟩ := hK k (Nat.le_floor hk)
  obtain ⟨Y,hgY,hy⟩ := (hY.and_eventually (eventually_ge_atTop X)).exists
  have hw : 0 ≤ deficit X := Finset.sum_nonneg fun _ _ => le_max_left _ _
  exact packet_ratio hA hR hz hw (by positivity)
    (hgY.trans (packetGap_cutoff hx hy hm t hu τ))

theorem deficitTest_of_packetGap (hg : MellinPacketGap) : DeficitTest :=
  deficitTest_of_ratio (deficitRatio_of_packetGap hg)

end AttackOnTPC.RHTPC
