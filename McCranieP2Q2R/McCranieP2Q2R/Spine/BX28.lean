import McCranieP2Q2R.Spine.Definitions

/-! BX28. Reconstruction before the primality and coprimality tests on R. -/

set_option autoImplicit false

namespace McCranieP2Q2R

variable {p q d k r : ℕ}

theorem H_split (h : d + k * E p q = N p q) :
    H p q = d * F p q + E p q * (k * F p q + 1) := by
  unfold H
  rw [← h]
  ring

theorem coprime_E_of_split (a : Admissible p q) (h : d + k * E p q = N p q) :
    Nat.Coprime d (E p q) := by
  apply (Nat.coprime_add_mul_right_left d (E p q) k).mp
  rw [h]
  exact (Nat.coprime_sub_self_right (N_le_S p q)).mpr a.cop

namespace FactorData

theorem H_eq (h : FactorData p q d k r) :
    H p q = d * (E p q * r + F p q) := by
  rw [H_split h.splitN, ← h.splitR]
  ring

theorem balance (h : FactorData p q d k r) : Balance p q k r := by
  unfold Balance
  rw [← h.splitN, add_mul, h.splitR]
  ring

theorem k_lt_p (h : FactorData p q d k r) (hp : 0 < p) : k < p := by
  have hn := h.splitN
  have he := N_lt_mul_E hp q
  by_contra hkp
  have hm := Nat.mul_le_mul_right (E p q) (Nat.le_of_not_gt hkp)
  omega

theorem k_lt_r (h : FactorData p q d k r) : k < r := by
  have hn := h.splitN
  have hr := h.splitR
  have hdf : d ≤ F p q := le_trans (by omega : d ≤ N p q) (N_le_F p q)
  by_contra hkr
  have hm := Nat.mul_le_mul hdf (Nat.le_of_not_gt hkr)
  rw [Nat.mul_comm (F p q) k] at hm
  omega

theorem K_eq (h : FactorData p q d k r) : K p q d = k := by
  unfold K
  rw [← h.splitN, Nat.add_sub_cancel_left, Nat.mul_div_cancel _ (E_pos p q)]

theorem quotient (h : FactorData p q d k r) : H p q / d = E p q * r + F p q :=
  Nat.div_eq_of_eq_mul_right h.pos h.H_eq

theorem R_eq (h : FactorData p q d k r) : R p q d = r := by
  unfold R
  rw [h.quotient, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (E_pos p q)]

theorem D_eq (h : FactorData p q d k r) : D p q k = d := by
  unfold D
  rw [← h.splitN, Nat.add_sub_cancel]

theorem mem (h : FactorData p q d k r) (ho : Odd k) (hk : 3 ≤ k) :
    d ∈ candidates p q := by
  have hn := h.splitN
  have hm := Nat.mul_le_mul_right (E p q) hk
  refine mem_candidates.mpr ⟨h.pos, ⟨_, h.H_eq⟩, by omega, ?_⟩
  apply (Nat.modEq_iff_exists_eq_add (by omega : d + E p q ≤ N p q)).mpr
  obtain ⟨t, ht⟩ := ho
  refine ⟨t, ?_⟩
  rw [← hn, ht]
  ring

end FactorData

theorem Balance.toFactorData (h : Balance p q k r) :
    FactorData p q (D p q k) k r := by
  have he : N p q * r = k * E p q * r + (k * F p q + 1) := by
    calc
      _ = 1 + k * (E p q * r + F p q) := h
      _ = _ := by ring
  have ht : k * E p q < N p q := by
    by_contra hn
    have hm := Nat.mul_le_mul_right r (Nat.le_of_not_gt hn)
    omega
  have hn : D p q k + k * E p q = N p q := Nat.sub_add_cancel ht.le
  refine ⟨Nat.sub_pos_of_lt ht, hn, ?_⟩
  have hm := congrArg (fun x : ℕ => x * r) hn
  change (D p q k + k * E p q) * r = N p q * r at hm
  rw [add_mul] at hm
  omega

/-- (69). The splits and the quotient theorem certify all natural operations. -/
theorem BX28 (a : Admissible p q) (hd : d ∈ candidates p q) :
    Odd (K p q d) ∧ 3 ≤ K p q d ∧ FactorData p q d (K p q d) (R p q d) := by
  obtain ⟨hpos, hdiv, hsize, hmod⟩ := mem_candidates.mp hd
  obtain ⟨t, ht⟩ :=
    (Nat.modEq_iff_exists_eq_add (by omega : d + E p q ≤ N p q)).mp hmod
  let j := 2 * t + 1
  have hn : d + j * E p q = N p q := by
    calc
      _ = d + E p q + 2 * E p q * t := by unfold j; ring
      _ = _ := ht.symm
  have hj : 3 ≤ j := by
    exact Nat.le_of_mul_le_mul_right (by omega : 3 * E p q ≤ j * E p q) (E_pos p q)
  have he : d ∣ E p q * (j * F p q + 1) := by
    apply (Nat.dvd_add_iff_right (Nat.dvd_mul_right d (F p q))).mpr
    rw [← H_split hn]
    exact hdiv
  obtain ⟨s, hs⟩ := (coprime_E_of_split a hn).dvd_of_dvd_mul_left he
  have f : FactorData p q d j s := ⟨hpos, hn, hs.symm⟩
  rw [f.K_eq, f.R_eq]
  exact ⟨⟨t, rfl⟩, hj, f⟩

/-- Exact numerators, with strict bounds on the recovered coordinates. -/
theorem BX28_exact (a : Admissible p q) (hd : d ∈ candidates p q) :
    N p q - d = K p q d * E p q ∧
    H p q = d * (H p q / d) ∧
    H p q / d - F p q = E p q * R p q d ∧
    F p q < H p q / d ∧ K p q d < p ∧ K p q d < R p q d := by
  obtain ⟨_, hk, f⟩ := BX28 a hd
  have hn := f.splitN
  have hw := f.quotient
  have hkr := f.k_lt_r
  have hpos := Nat.mul_pos (E_pos p q) (by omega : 0 < R p q d)
  refine ⟨by omega, ?_, by omega, by omega, f.k_lt_p a.hp.pos, hkr⟩
  rw [hw]
  exact f.H_eq

theorem BX28_reverse (ho : Odd k) (hk : 3 ≤ k) (h : Balance p q k r) :
    D p q k ∈ candidates p q ∧ K p q (D p q k) = k ∧ R p q (D p q k) = r :=
  ⟨h.toFactorData.mem ho hk, h.toFactorData.K_eq, h.toFactorData.R_eq⟩

/-- The bijection includes composite values of the last coordinate. -/
def BX28_equiv (a : Admissible p q) :
    {d // d ∈ candidates p q} ≃
      {x : ℕ × ℕ // Odd x.1 ∧ 3 ≤ x.1 ∧ Balance p q x.1 x.2} where
  toFun x := ⟨(K p q x.val, R p q x.val), (BX28 a x.property).1,
    (BX28 a x.property).2.1, (BX28 a x.property).2.2.balance⟩
  invFun x := ⟨D p q x.val.1, x.property.2.2.toFactorData.mem x.property.1 x.property.2.1⟩
  left_inv x := Subtype.ext (BX28 a x.property).2.2.D_eq
  right_inv x := Subtype.ext (Prod.ext x.property.2.2.toFactorData.K_eq
    x.property.2.2.toFactorData.R_eq)

end McCranieP2Q2R
