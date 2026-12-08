import FRONTDOOR_SPECIALISATION_1.NATIVE_PACKAGE.WX_PADIC_RESIDUE_MAP_uncompiled
import FRONTDOOR_SPECIALISATION_1.NATIVE_PACKAGE.BRIDGE_WX01_WX02.Supplication_02_Valuation_uncompiled
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
WX01.2–WX01.6. Source-derived rational rows, with a precise selection:
all deepest-layer pole contributions whose monomial probe is in the zero
residue class modulo p^a. Separate the order-seven diagonal and order-six
off-diagonal poles. Other residue classes are not asserted annihilated.

There are at most p nonzero columns, uniformly in K for each fixed p.
The row indexing is padded, to avoid a choice depending on nonvanishing.
-/
noncomputable section
open scoped BigOperators
namespace NumberTheory.FrontdoorSpecialisation1.WX01

abbrev RowIndex (p : ℕ) := Fin p × Fin p × Fin 2

def probe (p K : ℕ) (i : RowIndex p) : ℕ :=
  i.1.val * scale p K

def poleNumber (p K : ℕ) (i : RowIndex p) : ℕ :=
  (i.2.1.val + 1) * scale p K

def poleIndex (p K : ℕ) (i : RowIndex p) : ℕ :=
  poleNumber p K i - 1

def jetOrder (p : ℕ) (i : RowIndex p) : ℕ :=
  if i.2.2.val = 0 then 7 else 6

/-- Rational coefficient of the selected principal contribution, evaluated
at shift zero. Its pole is minus poleNumber, and its Laurent order is
jetOrder. The exact p-adic denominator order is separately 7 * depth. -/
def rowEntry (p K : ℕ) (i : RowIndex p) (t : ℕ) : ℚ :=
  if probe p K i ≤ K ∧ poleIndex p K i < K ∧ t ≤ K ∧
      (i.2.2.val = 0 ↔ probe p K i = t)
  then deepTerm p K (probe p K i) t (poleIndex p K i)
  else 0

def rowEquiv (p : ℕ) : Fin (Fintype.card (RowIndex p)) ≃ RowIndex p :=
  (Fintype.equivFin (RowIndex p)).symm

def matrix (p K : ℕ) :
    Matrix (Fin (Fintype.card (RowIndex p))) (Fin (K+1)) ℚ :=
  fun i j => rowEntry p K (rowEquiv p i) j.val

theorem rowEntry_val {p K : ℕ} (hp : Nat.Prime p) (hp11 : 11 ≤ p)
    (i : RowIndex p) (t : ℕ) (hne : rowEntry p K i t ≠ 0) :
    padicValRat p (rowEntry p K i t) = -(7 * (depth p K : ℤ)) := by
  by_cases h : probe p K i ≤ K ∧ poleIndex p K i < K ∧ t ≤ K ∧
      (i.2.2.val = 0 ↔ probe p K i = t)
  · have hd : deepTerm p K (probe p K i) t (poleIndex p K i) ≠ 0 := by
      simpa [rowEntry, h] using hne
    simpa [rowEntry, h] using
      deepTerm_nonzero_val hp hp11 h.1 h.2.2.1 h.2.1 hd
  · simp [rowEntry, h] at hne

theorem dvd_of_dvd_gap {q r t : ℕ} (hr : q ∣ r) (hg : q ∣ gap r t) :
    q ∣ t := by
  by_cases h : r ≤ t
  · have hg' : q ∣ t-r := by
      simpa [gap, min_eq_left h, max_eq_right h] using hg
    have heq : r + (t-r) = t := by omega
    rw [← heq]
    exact dvd_add hr hg'
  · have htr : t ≤ r := by omega
    have hg' : q ∣ r-t := by
      simpa [gap, min_eq_right htr, max_eq_left htr] using hg
    have heq : r - (r-t) = t := by omega
    rw [← heq]
    exact Nat.dvd_sub hr hg'

/-- The selected deepest rows are supported only on columns in the same
zero residue class. This is the quantitative arithmetic sparsity. -/
theorem rowEntry_nonzero_dvd {p K : ℕ} (i : RowIndex p) (t : ℕ)
    (hne : rowEntry p K i t ≠ 0) : scale p K ∣ t := by
  have hprobe : scale p K ∣ probe p K i :=
    ⟨i.1.val, by simp [probe, Nat.mul_comm]⟩
  by_cases h : probe p K i ≤ K ∧ poleIndex p K i < K ∧ t ≤ K ∧
      (i.2.2.val = 0 ↔ probe p K i = t)
  · have hd : deepTerm p K (probe p K i) t (poleIndex p K i) ≠ 0 := by
      simpa [rowEntry, h] using hne
    by_cases hc : 0 < depth p K ∧
        scale p K ∣ poleIndex p K i + 1 ∧
        (probe p K i = t ∨ scale p K ∣ gap (probe p K i) t)
    · rcases hc.2.2 with heq | hg
      · simpa [heq] using hprobe
      · exact dvd_of_dvd_gap hprobe hg
    · simp [deepTerm, hc] at hd
  · simp [rowEntry, h] at hne

theorem quotient_lt_prime {p K t : ℕ} (hp : Nat.Prime p) (ht : t ≤ K) :
    t / scale p K < p := by
  apply (Nat.div_lt_iff_lt_mul (scale_pos hp.pos)).2
  exact ht.trans_lt (by
    simpa [Nat.mul_comm] using (K_lt_next_scale (K := K) hp.one_lt))

/-- The padded rows enumerate every valid pole and probe of the chosen
residue class, for either of the two Laurent orders. -/
theorem every_selected_pole_probe {p K r n : ℕ} (hp : Nat.Prime p)
    (hr : r ≤ K) (hn : n < K) (hrd : scale p K ∣ r)
    (hnd : scale p K ∣ n+1) (kind : Fin 2) :
    ∃ i : RowIndex p, probe p K i = r ∧ poleIndex p K i = n ∧
      i.2.2 = kind := by
  have hrl := quotient_lt_prime hp hr
  have hnl := quotient_lt_prime hp (show n+1 ≤ K by omega)
  have hnpos : 0 < (n+1) / scale p K := by
    by_contra h
    have hz : (n+1) / scale p K = 0 := by omega
    have hm := Nat.div_mul_cancel hnd
    rw [hz, zero_mul] at hm
    omega
  let i : RowIndex p :=
    (⟨r / scale p K, hrl⟩, ⟨(n+1) / scale p K - 1, by omega⟩, kind)
  refine ⟨i, ?_, ?_, rfl⟩
  · exact Nat.div_mul_cancel hrd
  · change (((n+1) / scale p K - 1 + 1) * scale p K) - 1 = n
    rw [Nat.sub_add_cancel (show 1 ≤ (n+1) / scale p K by omega),
      Nat.div_mul_cancel hnd] <;> omega

/-- Rank upper bound on the actual matrix, not a row-count bound inferred
from local determinant nonvanishing. It is uniform in the truncation. -/
theorem matrix_rank_le_prime {p K : ℕ} (hp : Nat.Prime p) :
    (matrix p K).rank ≤ p := by
  classical
  let S : Finset (Fin (K+1)) :=
    Finset.univ.filter (fun j => scale p K ∣ j.val)
  have hcard : S.card ≤ p := by
    have h := Finset.card_le_card_of_injOn (s := S) (t := Finset.range p)
      (fun j : Fin (K+1) => j.val / scale p K)
      (by
        intro j hj
        exact Finset.mem_range.mpr (quotient_lt_prime hp (Nat.le_of_lt_succ j.isLt)))
      (by
        intro j hj k hk hEq
        have hjd : scale p K ∣ j.val := (Finset.mem_filter.mp hj).2
        have hkd : scale p K ∣ k.val := (Finset.mem_filter.mp hk).2
        apply Fin.ext
        calc
          j.val = (j.val / scale p K) * scale p K :=
            (Nat.div_mul_cancel hjd).symm
          _ = (k.val / scale p K) * scale p K := by rw [hEq]
          _ = k.val := Nat.div_mul_cancel hkd)
    simpa using h
  have hs : Function.support (matrix p K).transpose.row ⊆ (S : Set (Fin (K+1))) := by
    intro j hj
    change j ∈ S
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    by_contra hd
    apply hj
    funext i
    change rowEntry p K (rowEquiv p i) j.val = 0
    by_contra hne
    exact hd (rowEntry_nonzero_dvd (rowEquiv p i) j.val hne)
  calc
    (matrix p K).rank = (matrix p K).transpose.rank :=
      (Matrix.rank_transpose (matrix p K)).symm
    _ ≤ S.card := Matrix.rank_le_card_of_support_subset (matrix p K).transpose S hs
    _ ≤ p := hcard

/-- The selected layer is not an empty or zero-map trick. For K >= p,
the source pole q=p^a connects the monomials 1 and x^q. -/
theorem matrix_nonzero_of_prime_le {p K : ℕ}
    (hp : Nat.Prime p) (hK : p ≤ K) :
    ∃ i : Fin (Fintype.card (RowIndex p)), ∃ j : Fin (K+1),
      matrix p K i j ≠ 0 := by
  let q := scale p K
  have hq : 0 < q := scale_pos hp.pos
  have hqK : q ≤ K := scale_le (by have := hp.pos; omega)
  have ha := depth_pos hp.one_lt hK
  have hn : q-1 < K := by omega
  have h0q : 0 ≠ q := by omega
  have hnd : scale p K ∣ (q-1)+1 := by
    rw [Nat.sub_add_cancel (show 1 ≤ q by omega)] <;> exact dvd_rfl
  have hgap : gap 0 q = q := by simp [gap]
  have hmem : min 0 q ≤ q-1 ∧ q-1 < max 0 q := by
    simp only [Nat.zero_le, min_eq_left, max_eq_right, true_and]
    omega
  have hc : 0 < depth p K ∧ scale p K ∣ (q-1)+1 ∧
      (0 = q ∨ scale p K ∣ gap 0 q) :=
    ⟨ha, hnd, Or.inr (by rw [hgap] <;> exact dvd_rfl)⟩
  have hd : deepTerm p K 0 q (q-1) ≠ 0 := by
    rw [deepTerm, if_pos hc, poleTerm_off 0 q (q-1) h0q hmem, hgap]
    positivity
  obtain ⟨i, hip, hin, hik⟩ :=
    every_selected_pole_probe hp (show 0 ≤ K by omega) hn
      (dvd_zero (scale p K)) hnd (1 : Fin 2)
  let e := Fintype.equivFin (RowIndex p)
  refine ⟨e i, ⟨q, by omega⟩, ?_⟩
  change rowEntry p K (e.symm (e i)) q ≠ 0
  rw [Equiv.symm_apply_apply]
  have hkind : i.2.2.val = 1 := congrArg Fin.val hik
  have hrow : probe p K i ≤ K ∧ poleIndex p K i < K ∧ q ≤ K ∧
      (i.2.2.val = 0 ↔ probe p K i = q) := by
    simp [hip, hin, hn, hqK, hkind, h0q]
  rw [rowEntry, if_pos hrow, hip, hin]
  exact hd

/-- Construct the existing exposed WX01 input on the original carrier.
All nonzero entries have the explicitly derived valuation, not a
valuation field defined by reading back an arbitrary matrix. -/
def constructed (P : PrimeFamily) : WX_PADIC_RESIDUE_MAP P where
  rowCount := fun p _ => Fintype.card (RowIndex p.val)
  pole := fun p h i => -(poleNumber p.val (7*h) (rowEquiv p.val i) : ℤ)
  jetOrder := fun p _ i => jetOrder p.val (rowEquiv p.val i)
  residueMatrix := fun p h => matrix p.val (7*h)
  leadingValuation := fun p h _ _ => -(7 * (depth p.val (7*h) : ℤ))
  valuation_exact := by
    intro p h i j hne
    exact rowEntry_val (P.prime_mem p.val p.property) (P.lower_mem p.val p.property)
      (rowEquiv p.val i) j.val hne

theorem constructed_rank_le_prime (P : PrimeFamily) (p : PrimeIndex P) (h : ℕ) :
    ((constructed P).residueMatrix p h).rank ≤ p.val :=
  matrix_rank_le_prime (P.prime_mem p.val p.property)

theorem constructed_rowCount (P : PrimeFamily) (p : PrimeIndex P) (h : ℕ) :
    (constructed P).rowCount p h = 2 * p.val * p.val := by
  simp [constructed, RowIndex, Fintype.card_prod] <;> ring

end NumberTheory.FrontdoorSpecialisation1.WX01
