import RiemannWetzel.Spine.Comparison

/-! BX03. Identify the actual upper divisor, including ties, from a paired expansion. -/
noncomputable section
namespace RiemannWetzel.Spectrum
open Set
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {D : Spectrum}

theorem rho_im (D : Spectrum) (n : ℕ) : (D.rho n).im = D.g n := by simp [rho, half]
theorem rho_eq (D : Spectrum) (n : ℕ) : D.rho n = half + D.w n := by
  simp [rho, w, add_assoc]

theorem xi_fiber (hx : D.XiExpansion) (z : ℂ) (hz : 0 < z.im) :
    {n | D.rho n = z}.Finite ∧ {n | D.rho n = z}.ncard = analyticOrderNatAt xi z := by
  obtain ⟨k,C,hx⟩ := hx
  have hn : z - half ≠ 0 := by
    intro he
    rw [sub_eq_zero.mp he] at hz
    simp [half] at hz
  have h := hx.2.2.2.1 (z-half) hn
  have he : {n | D.w n = z - half ∨ D.w n = -(z-half)} = {n | D.rho n = z} := by
    ext n
    simp only [mem_setOf_eq, rho_eq]
    constructor
    · rintro (ha|ha)
      · rw [ha]; ring
      · have ht := congrArg Complex.im ha
        simp [w,half] at ht
        linarith [D.positive n]
    · intro ha
      left
      rw [← ha]
      ring
  rw [he, show half + (z - half) = z by ring] at h
  exact h

theorem xi_occurs_iff (hx : D.XiExpansion) {z : ℂ} (hz : 0 < z.im) :
    xi z = 0 ↔ ∃ n, D.rho n = z := by
  obtain ⟨hf, he⟩ := xi_fiber hx z hz
  have hn : xi z = 0 ↔ analyticOrderNatAt xi z ≠ 0 := by
    rw [analyticOrderNatAt, Ne, ENat.toNat_eq_zero, or_iff_left (xi_order_ne_top z)]
    exact (xi_analytic z (mem_univ z)).analyticOrderAt_ne_zero.symm
  rw [hn, ← he, ← Nat.pos_iff_ne_zero, Set.ncard_pos hf] <;> rfl

theorem xi_at_rho (hx : D.XiExpansion) (i : ℕ) : xi (D.rho i) = 0 :=
  (xi_occurs_iff hx (z := D.rho i) (by rw [rho_im]; exact D.positive i)).mpr ⟨i,rfl⟩

theorem xi_reads (hx : D.XiExpansion) : D.Reads xi D.a := by
  intro T k ht hu
  let Z := (xi_finiteBands T).toFinset
  have hm (z : ℂ) : z ∈ Z ↔ z ∈ upperBand xi T := (xi_finiteBands T).mem_toFinset
  have hzeta (i : ℕ) : D.rho i ∈ Z ↔ D.a i ≤ T^2 := by
    rw [hm]
    change (xi (D.rho i) = 0 ∧ 0 < (D.rho i).im ∧ (D.rho i).im ≤ T) ↔ _
    rw [rho_im]
    exact ⟨fun h => pow_le_pow_left₀ (D.positive i).le h.2.2 2,
      fun h => ⟨xi_at_rho hx i, D.positive i, by unfold a at h; nlinarith [D.positive i]⟩⟩
  unfold count
  rw [dif_pos (xi_finiteBands T)]
  calc
    _ = ∑ z ∈ Z, ∑ i ∈ Finset.range k, if z = D.rho i then (1 : ℕ) else 0 := by
      refine Finset.sum_congr rfl ?_
      intro z hz
      have hh := (hm z).mp hz
      have he : {n | D.rho n = z} =
          ↑((Finset.range k).filter (fun n => z = D.rho n)) := by
        ext n
        simp only [mem_setOf_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
        constructor
        · intro hn
          refine ⟨lt_of_not_ge ?_,hn.symm⟩
          intro hkn
          have him : D.g n = z.im := (D.rho_im n).symm.trans (congrArg Complex.im hn)
          exact hu.not_ge ((D.sorted hkn).trans (him.trans_le hh.2.2))
        · exact fun h => h.2.symm
      rw [← (xi_fiber hx z hh.2.1).2, he, Set.ncard_coe_finset, ← Finset.sum_filter]
      simp
    _ = ∑ i ∈ Finset.range k, ∑ z ∈ Z, if z = D.rho i then (1 : ℕ) else 0 := Finset.sum_comm
    _ = prefixCount D.a T k := by
      unfold prefixCount
      refine Finset.sum_congr rfl ?_
      intro i _
      by_cases hi : D.rho i ∈ Z
      · rw [if_pos ((hzeta i).mp hi)]
        rw [Finset.sum_eq_single_of_mem (D.rho i) hi]
        · exact if_pos rfl
        · exact fun _ _ hne => if_neg hne
      · rw [if_neg (mt (hzeta i).mpr hi)]
        refine Finset.sum_eq_zero ?_
        intro z hz
        have hne : z ≠ D.rho i := by
          intro heq
          rw [heq] at hz
          exact hi hz
        exact if_neg hne

theorem bx03 (hx : D.XiExpansion) : D.Identifies where
  actual := xi_at_rho hx
  occurs := fun z _ hz => xi_fiber hx z hz
  heights := by
    intro t
    constructor
    · rintro ⟨ht,z,hz,he⟩
      obtain ⟨n,hn⟩ := (xi_occurs_iff hx (z := z) (show 0 < z.im by rw [he]; exact ht)).mp hz
      exact ⟨n, by rw [← rho_im, hn, he]⟩
    · rintro ⟨n, rfl⟩
      exact ⟨D.positive n, D.rho n, xi_at_rho hx n, D.rho_im n⟩
  counts := xi_reads hx

end RiemannWetzel.Spectrum
end
