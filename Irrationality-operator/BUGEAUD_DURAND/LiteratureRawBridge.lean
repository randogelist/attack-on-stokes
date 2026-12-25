import BUGEAUD_DURAND.LowerMergePrelean
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Rat.Cast.CharZero

/-! Translate the raw (not necessarily coprime) rational approximation
sets used in the literature to the literal remote reduced witnesses.
Removing the countable rational set costs no Hausdorff dimension. -/
namespace BugeaudDurand.LiteratureRawBridge

open Set
open scoped ENNReal BigOperators

noncomputable section

def RawCofinal (x t : ℝ) : Prop :=
  ∀ N : ℕ, ∃ p q : ℤ, 0 < q ∧ (N:ℤ) ≤ q ∧
    |x-(p:ℝ)/(q:ℝ)| < (q:ℝ)^(-t)

def rawCantorApproximation (t : ℝ) : Set ℝ :=
  {x | x ∈ cantorSet ∧ RawCofinal x t}

/-- He–Liao's raw form |qx-p|<q^{-tau}, with t=1+tau. -/
theorem BD_raw_inequality_iff (x t : ℝ) (p q : ℤ) (hq : 0 < q) :
    |(q:ℝ)*x-(p:ℝ)| < (q:ℝ)^(1-t) ↔
      |x-(p:ℝ)/(q:ℝ)| < (q:ℝ)^(-t) := by
  have hqR : (0:ℝ) < q := by exact_mod_cast hq
  have he : |(q:ℝ)*x-(p:ℝ)| = (q:ℝ)*|x-(p:ℝ)/(q:ℝ)| := by
    calc
      _ = |(q:ℝ)*(x-(p:ℝ)/(q:ℝ))| := by
        congr 1
        field_simp [hqR.ne'] <;> ring
      _ = _ := by rw [abs_mul,abs_of_pos hqR]
  have hp : (q:ℝ)^(1-t) = (q:ℝ)*(q:ℝ)^(-t) := by
    rw [sub_eq_add_neg,Real.rpow_add hqR,Real.rpow_one]
  rw [he,hp,mul_lt_mul_iff_of_pos_left hqR]

def reducePair (p q : ℤ) : ℤ × ℤ :=
  ((Rat.divInt p q).num,(Rat.divInt p q).den)

theorem BD_reducePair_value (p q : ℤ) :
    ((reducePair p q).1:ℝ)/((reducePair p q).2:ℝ) = (p:ℝ)/(q:ℝ) := by
  let r : ℚ := Rat.divInt p q
  have he : (r:ℝ) = (p:ℝ)/(q:ℝ) := Rat.cast_divInt p q
  have hc : (r:ℝ) = (r.num:ℝ)/(r.den:ℝ) := Rat.cast_def r
  simpa [reducePair,r] using hc.symm.trans he

theorem BD_reducePair_witness (x t : ℝ) (ht : 0 < t)
    (p q : ℤ) (hq : 0 < q)
    (herr : |x-(p:ℝ)/(q:ℝ)| < (q:ℝ)^(-t)) :
    reducePair p q ∈ rationalWitnesses x t := by
  let r : ℚ := Rat.divInt p q
  have hd : 0 < r.den := r.den_pos
  have hdZ : (0:ℤ) < (r.den:ℤ) := by exact_mod_cast hd
  have hdvd : ((r.den:ℤ) ∣ q) := Rat.den_dvd p q
  have hle : (r.den:ℤ) ≤ q := Int.le_of_dvd hq hdvd
  have hdR : 0 < (r.den:ℝ) := by exact_mod_cast hd
  have hleR : (r.den:ℝ) ≤ (q:ℝ) := by exact_mod_cast hle
  refine ⟨hdZ,?_,?_⟩
  · change Int.gcd r.num (r.den:ℤ)=1
    simpa [Int.gcd] using r.reduced
  · rw [BD_reducePair_value]
    exact herr.trans_le (Real.rpow_le_rpow_of_nonpos hdR hleR (neg_nonpos.mpr ht.le))

/-- Infinite raw approximants of an irrational cannot all reduce to a
finite family: the reciprocals of the positive rational errors in any
finite family provide an explicit denominator bound. -/
theorem BD_rawCofinal_infinite_reduced (x t : ℝ) (ht : 1 ≤ t)
    (hirr : Irrational x) (A : RawCofinal x t) :
    (rationalWitnesses x t).Infinite := by
  classical
  by_contra hn
  have hF : (rationalWitnesses x t).Finite := Set.not_infinite.mp hn
  let B : ℝ := ∑ pq ∈ hF.toFinset, (|x-(pq.1:ℝ)/(pq.2:ℝ)|)⁻¹
  obtain ⟨N,hN⟩ := exists_nat_gt B
  obtain ⟨p,q,hq,hqN,herr⟩ := A N
  let pq := reducePair p q
  have hmem : pq ∈ rationalWitnesses x t :=
    BD_reducePair_witness x t (by linarith) p q hq herr
  let E : ℝ := |x-(pq.1:ℝ)/(pq.2:ℝ)|
  have hE : 0 < E := abs_pos.mpr (sub_ne_zero.mpr (hirr.ne_rational pq.1 pq.2))
  have hB : E⁻¹ ≤ B := by
    unfold B E
    exact Finset.single_le_sum
      (f := fun z : ℤ × ℤ => (|x-(z.1:ℝ)/(z.2:ℝ)|)⁻¹)
      (fun z _ => inv_nonneg.mpr (abs_nonneg _))
      (hF.mem_toFinset.mpr hmem)
  have hqR : (0:ℝ) < q := by exact_mod_cast hq
  have hq1Z : (1:ℤ) ≤ q := by omega
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast hq1Z
  have he : E < (q:ℝ)^(-t) := by
    dsimp [E,pq]
    rwa [BD_reducePair_value]
  have hsmall : E < (q:ℝ)⁻¹ := by
    calc
      _ < (q:ℝ)^(-t) := he
      _ ≤ (q:ℝ)^(-1:ℝ) := Real.rpow_le_rpow_of_exponent_le hq1 (by linarith)
      _ = _ := by rw [Real.rpow_neg hqR.le,Real.rpow_one]
  have hprod : E*(q:ℝ) < 1 :=
    (lt_div_iff₀ hqR).mp (by simpa [one_div] using hsmall)
  have hqB : (q:ℝ) < E⁻¹ :=
    by
      rw [← one_div]
      exact (lt_div_iff₀ hE).mpr (by simpa [mul_comm] using hprod)
  have hNR : (N:ℝ) ≤ (q:ℝ) := by exact_mod_cast hqN
  linarith

theorem BD_raw_dim_le_reduced (t : ℝ) (ht : 1 ≤ t) :
    dimH (rawCantorApproximation t) ≤ dimH (approximationSet t) := by
  let R : Set ℝ := Set.range ((↑) : ℚ → ℝ)
  have hR : R.Countable := Set.countable_range _
  have hs : rawCantorApproximation t ⊆ approximationSet t ∪ R := by
    intro x hx
    by_cases hI : Irrational x
    · exact Or.inl ⟨hx.1,hI,BD_rawCofinal_infinite_reduced x t ht hI hx.2⟩
    · right
      change ¬x ∉ R at hI
      exact not_not.mp hI
  calc
    _ ≤ dimH (approximationSet t ∪ R) := dimH_mono hs
    _ = _ := by rw [dimH_union,dimH_countable hR,max_eq_left zero_le]

#print axioms BD_raw_inequality_iff
#print axioms BD_reducePair_value
#print axioms BD_reducePair_witness
#print axioms BD_rawCofinal_infinite_reduced
#print axioms BD_raw_dim_le_reduced

end
end BugeaudDurand.LiteratureRawBridge
