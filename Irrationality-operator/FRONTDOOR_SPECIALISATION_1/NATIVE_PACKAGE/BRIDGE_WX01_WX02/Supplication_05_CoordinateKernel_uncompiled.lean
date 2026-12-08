import FRONTDOOR_SPECIALISATION_1.NATIVE_PACKAGE.BRIDGE_WX01_WX02.Supplication_04_Kernel_uncompiled

/-!
WX01 exact coordinate kernel of the selected deepest zero-residue class.
Every multiple of q = p^log_p K has an isolating row when K >= p.
This is stronger than the previous upper bound on rank.
It also records the limitation: the map is equivalent to deleting those
coordinates, not to annihilating the deepest layer in every residue class.
-/
noncomputable section
open scoped BigOperators
namespace NumberTheory.FrontdoorSpecialisation1.WX01

theorem rowEntry_order_match {p K : ℕ} {i : RowIndex p} {t : ℕ}
    (hne : rowEntry p K i t ≠ 0) :
    (i.2.2.val = 0 ↔ probe p K i = t) := by
  by_contra hc
  exact hne (by simp [rowEntry, hc])

theorem rowEntry_source_nonzero {p K : ℕ} {i : RowIndex p} {t : ℕ}
    (hne : rowEntry p K i t ≠ 0) :
    poleTerm (probe p K i) t (poleIndex p K i) ≠ 0 := by
  intro hz
  exact hne (by simp [rowEntry, deepTerm, hz])

/-- An order-seven pole row with probe t isolates each positive
multiple t of q, using the pole -q. -/
theorem row_isolates_positive {p K t : ℕ}
    (hp : Nat.Prime p) (hK : p ≤ K) (htK : t ≤ K)
    (ht : 0 < t) (hdiv : scale p K ∣ t) :
    ∃ i : RowIndex p, rowEntry p K i t ≠ 0 ∧
      ∀ u : ℕ, u ≠ t → rowEntry p K i u = 0 := by
  let q := scale p K
  have hq : 0 < q := scale_pos hp.pos
  have hqt : q ≤ t := Nat.le_of_dvd ht hdiv
  have hn : q-1 < K := by omega
  have hnt : q-1 < t := by omega
  have ha := depth_pos hp.one_lt hK
  have hnd : scale p K ∣ (q-1)+1 := by
    rw [Nat.sub_add_cancel (show 1 ≤ q by omega)] <;> exact dvd_rfl
  obtain ⟨i, hip, hin, hik⟩ :=
    every_selected_pole_probe hp htK hn hdiv hnd (0 : Fin 2)
  have hkind : i.2.2.val = 0 := congrArg Fin.val hik
  have hrow : probe p K i ≤ K ∧ poleIndex p K i < K ∧ t ≤ K ∧
      (i.2.2.val = 0 ↔ probe p K i = t) := by
    simp [hip, hin, hkind, htK, hn]
  have hc : 0 < depth p K ∧ scale p K ∣ (q-1)+1 ∧
      (t = t ∨ scale p K ∣ gap t t) :=
    ⟨ha, hnd, Or.inl rfl⟩
  refine ⟨i, ?_, ?_⟩
  · rw [rowEntry, if_pos hrow, hip, hin, deepTerm, if_pos hc,
      poleTerm_diag t (q-1) hnt]
    have hnQ : (((q-1+1 : ℕ) : ℚ)) ≠ 0 := by positivity
    exact neg_ne_zero.mpr (div_ne_zero (by norm_num) (pow_ne_zero _ hnQ))
  · intro u hu
    by_contra hne
    have hm := rowEntry_order_match hne
    exact hu ((hip.symm.trans (hm.mp hkind)).symm)

/-- The order-six row with probe q and pole -q isolates the constant
coefficient. The only possible nonzero columns are multiples of q,
and the source interval requires t < q. -/
theorem row_isolates_zero {p K : ℕ}
    (hp : Nat.Prime p) (hK : p ≤ K) :
    ∃ i : RowIndex p, rowEntry p K i 0 ≠ 0 ∧
      ∀ u : ℕ, u ≠ 0 → rowEntry p K i u = 0 := by
  let q := scale p K
  have hq : 0 < q := scale_pos hp.pos
  have hK0 : K ≠ 0 := by have := hp.pos; omega
  have hqK : q ≤ K := scale_le hK0
  have ha := depth_pos hp.one_lt hK
  have hn : q-1 < K := by omega
  have hq0 : q ≠ 0 := Nat.ne_of_gt hq
  have hnd : scale p K ∣ (q-1)+1 := by
    rw [Nat.sub_add_cancel (show 1 ≤ q by omega)] <;> exact dvd_rfl
  have hgap : gap q 0 = q := by simp [gap]
  have hmem : min q 0 ≤ q-1 ∧ q-1 < max q 0 := by
    simp only [Nat.zero_le, min_eq_right, max_eq_left, true_and]
    omega
  have hc : 0 < depth p K ∧ scale p K ∣ (q-1)+1 ∧
      (q = 0 ∨ scale p K ∣ gap q 0) := by
    refine ⟨ha, hnd, Or.inr ?_⟩
    rw [hgap] <;> exact dvd_rfl
  obtain ⟨i, hip, hin, hik⟩ :=
    every_selected_pole_probe hp hqK hn
      (show scale p K ∣ q from dvd_rfl) hnd (1 : Fin 2)
  have hkind : i.2.2.val = 1 := congrArg Fin.val hik
  have hrow : probe p K i ≤ K ∧ poleIndex p K i < K ∧ 0 ≤ K ∧
      (i.2.2.val = 0 ↔ probe p K i = 0) := by
    simp [hip, hin, hkind, hqK, hn, hq0]
  refine ⟨i, ?_, ?_⟩
  · rw [rowEntry, if_pos hrow, hip, hin, deepTerm, if_pos hc,
      poleTerm_off q 0 (q-1) hq0 hmem, hgap]
    positivity
  · intro u hu
    by_contra hne
    have hm := rowEntry_order_match hne
    have hqu : q ≠ u := by
      intro heq
      have hz : i.2.2.val = 0 := hm.mpr (hip.trans heq)
      omega
    have hs := rowEntry_source_nonzero hne
    rw [hip, hin] at hs
    have hactive := poleTerm_off_active hqu hs
    have hlt : u < q := by
      by_contra h
      have hle : q ≤ u := by omega
      have hlo : q ≤ q-1 := by
        simpa [min_eq_left hle] using hactive.1
      omega
    have hd : q ∣ u := rowEntry_nonzero_dvd i u hne
    have hle : q ≤ u := Nat.le_of_dvd (Nat.pos_of_ne_zero hu) hd
    omega

theorem matrix_isolates_column {p K : ℕ} (hp : Nat.Prime p)
    (hK : p ≤ K) (j : Fin (K+1)) (hdiv : scale p K ∣ j.val) :
    ∃ i : Fin (Fintype.card (RowIndex p)), matrix p K i j ≠ 0 ∧
      ∀ k : Fin (K+1), k ≠ j → matrix p K i k = 0 := by
  have hjK : j.val ≤ K := Nat.le_of_lt_succ j.isLt
  have h : ∃ i : RowIndex p, rowEntry p K i j.val ≠ 0 ∧
      ∀ u : ℕ, u ≠ j.val → rowEntry p K i u = 0 := by
    by_cases hj : j.val = 0
    · simpa only [hj] using row_isolates_zero hp hK
    · exact row_isolates_positive hp hK hjK (Nat.pos_of_ne_zero hj) hdiv
  obtain ⟨i, hne, hzero⟩ := h
  refine ⟨(rowEquiv p).symm i, ?_, ?_⟩
  · simpa only [matrix, Equiv.apply_symm_apply] using hne
  · intro k hk
    have hk' : k.val ≠ j.val := fun heq => hk (Fin.ext heq)
    simpa only [matrix, Equiv.apply_symm_apply] using hzero k.val hk'

/-- The selected matrix has exactly the coordinate-vanishing kernel
described by the deepest prime-power multiples. -/
theorem matrix_kernel_iff_coordinate {p K : ℕ} (hp : Nat.Prime p)
    (hK : p ≤ K) (v : Fin (K+1) → ℚ) :
    (matrix p K).mulVecLin v = 0 ↔
      ∀ j : Fin (K+1), scale p K ∣ j.val → v j = 0 := by
  classical
  constructor
  · intro hv j hj
    obtain ⟨i, hne, hzero⟩ := matrix_isolates_column hp hK j hj
    have hi := congrFun hv i
    change (∑ k : Fin (K+1), matrix p K i k * v k) = 0 at hi
    rw [Fintype.sum_eq_single j
      (fun k hk => by rw [hzero k hk, zero_mul])] at hi
    exact (mul_eq_zero.mp hi).resolve_left hne
  · intro hv
    funext i
    change (∑ j : Fin (K+1), matrix p K i j * v j) = 0
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : matrix p K i j = 0
    · simp [hj]
    · have hd : scale p K ∣ j.val :=
        rowEntry_nonzero_dvd (rowEquiv p i) j.val hj
      simp [hv j hd]

theorem matrix_eq_zero_of_depth_zero {p K : ℕ} (ha : depth p K = 0) :
    matrix p K = 0 := by
  ext i j
  simp [matrix, rowEntry, deepTerm, ha]

def selectedColumns (p K : ℕ) : Finset (Fin (K+1)) :=
  Finset.univ.filter (fun j => scale p K ∣ j.val)

/-- Exact rank, not merely an upper bound. An invertible diagonal
submatrix is obtained by taking one isolating row per selected column. -/
theorem matrix_rank_eq_selectedColumns {p K : ℕ} (hp : Nat.Prime p)
    (hK : p ≤ K) :
    (matrix p K).rank = (selectedColumns p K).card := by
  classical
  let S := selectedColumns p K
  have hIso : ∀ j : S,
      ∃ i : Fin (Fintype.card (RowIndex p)),
        matrix p K i j.val ≠ 0 ∧
          ∀ k : Fin (K+1), k ≠ j.val → matrix p K i k = 0 := by
    intro j
    have hj : scale p K ∣ j.val.val :=
      (Finset.mem_filter.mp (show j.val ∈ selectedColumns p K from j.property)).2
    exact matrix_isolates_column hp hK j.val hj
  let row : S → Fin (Fintype.card (RowIndex p)) :=
    fun j => Classical.choose (hIso j)
  let D : Matrix S S ℚ := (matrix p K).submatrix row Subtype.val
  let d : S → ℚ := fun j => matrix p K (row j) j.val
  have hdne : ∀ j, d j ≠ 0 := fun j => (Classical.choose_spec (hIso j)).1
  have hD : D = Matrix.diagonal d := by
    ext i j
    change matrix p K (row i) j.val = Matrix.diagonal d i j
    by_cases hij : i = j
    · subst j
      exact (Matrix.diagonal_apply_eq d i).symm
    · have hji : j.val ≠ i.val := fun h => hij (Subtype.ext h.symm)
      have hz : matrix p K (row i) j.val = 0 :=
        (Classical.choose_spec (hIso i)).2 j.val hji
      rw [Matrix.diagonal_apply_ne d hij, hz]
  have hdet : D.det ≠ 0 := by
    rw [hD, Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr (fun j _ => hdne j)
  have hlo : S.card ≤ (matrix p K).rank := by
    calc
      S.card = Fintype.card S := (Fintype.card_coe S).symm
      _ = D.rank := (Matrix.rank_of_det_ne_zero hdet).symm
      _ ≤ (matrix p K).rank := Matrix.rank_submatrix_le _ _ _
  have hs : Function.support (matrix p K).transpose.row ⊆
      (S : Set (Fin (K+1))) := by
    intro j hj
    change j ∈ selectedColumns p K
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    by_contra hd
    apply hj
    funext i
    change rowEntry p K (rowEquiv p i) j.val = 0
    by_contra hne
    exact hd (rowEntry_nonzero_dvd (rowEquiv p i) j.val hne)
  have hhi : (matrix p K).rank ≤ S.card := by
    calc
      (matrix p K).rank = (matrix p K).transpose.rank :=
        (Matrix.rank_transpose (matrix p K)).symm
      _ ≤ S.card := Matrix.rank_le_card_of_support_subset _ S hs
  exact le_antisymm hhi hlo

/-- The selected column carrier is exactly the finite set of multiples
0,q,...,floor(K/q)q. The explicit equivalence removes the padded-row count
from the exact rank formula. -/
def selectedColumnsEquiv (p K : ℕ) (hp : 0 < p) :
    (selectedColumns p K : Type) ≃ Fin (K / scale p K + 1) := by
  let q := scale p K
  have hq : 0 < q := scale_pos hp
  refine
    { toFun := fun j => ⟨j.val.val / q, Nat.lt_succ_of_le
        (Nat.div_le_div_right (Nat.le_of_lt_succ j.val.isLt))⟩
      invFun := fun m => ⟨⟨q * m.val, Nat.lt_succ_of_le (by
        have hm : m.val ≤ K / q := Nat.le_of_lt_succ m.isLt
        have hmul := (Nat.le_div_iff_mul_le hq).mp hm
        simpa [Nat.mul_comm] using hmul)⟩, by
          apply Finset.mem_filter.mpr
          exact ⟨Finset.mem_univ _, ⟨m.val, rfl⟩⟩⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro j
    apply Subtype.ext
    apply Fin.ext
    change q * (j.val.val / q) = j.val.val
    have hj : q ∣ j.val.val := (Finset.mem_filter.mp
      (show j.val ∈ selectedColumns p K from j.property)).2
    simpa [Nat.mul_comm] using Nat.div_mul_cancel hj
  · intro m
    apply Fin.ext
    change q * m.val / q = m.val
    exact Nat.mul_div_cancel_left m.val hq

theorem selectedColumns_card (p K : ℕ) (hp : 0 < p) :
    (selectedColumns p K).card = K / scale p K + 1 := by
  have hc := Fintype.card_congr (selectedColumnsEquiv p K hp)
  simpa only [Fintype.card_coe, Fintype.card_fin] using hc

theorem matrix_rank_exact {p K : ℕ} (hp : Nat.Prime p) (hK : p ≤ K) :
    (matrix p K).rank = K / scale p K + 1 := by
  rw [matrix_rank_eq_selectedColumns hp hK, selectedColumns_card p K hp.pos]

/-- Compatibility with the original WX01 predicate and carrier. -/
theorem constructed_kernel_iff_coordinate (P : PrimeFamily)
    (p : PrimeIndex P) (h : ℕ) (hK : p.val ≤ 7*h) (v : Coeff h) :
    residueKernel P (constructed P) p h v ↔
      ∀ j : Fin (7*h+1), scale p.val (7*h) ∣ j.val → v j = 0 := by
  rw [residueKernel_iff_mem]
  change v ∈ LinearMap.ker (matrix p.val (7*h)).mulVecLin ↔ _
  rw [LinearMap.mem_ker]
  exact matrix_kernel_iff_coordinate (P.prime_mem p.val p.property) hK v

theorem constructed_rank_eq_selectedColumns (P : PrimeFamily)
    (p : PrimeIndex P) (h : ℕ) (hK : p.val ≤ 7*h) :
    ((constructed P).residueMatrix p h).rank =
      (selectedColumns p.val (7*h)).card :=
  matrix_rank_eq_selectedColumns (P.prime_mem p.val p.property) hK

end NumberTheory.FrontdoorSpecialisation1.WX01
