import KTheta6N.Spine.Small
import KTheta6N.Spine.Apery_Arith_Val
import KTheta6N.Spine.Apery_Arith_Pullback

/-!
# Small-prime determinant entry reduction for the exact KTheta family

Uncompiled candidate. The algebraic reduction below passes from a uniform
Gauss bound on every entry of an actual determinantal representation of
`Family.F n` to the exact coefficient cost required in the frozen chain.
It does NOT construct the representation or prove the entry bounds; those
remain explicit existential premises. No new axioms or proof admissions.
-/

namespace KTheta.CustomSmallEntry

open Filter Polynomial
open scoped BigOperators

noncomputable section

/-- The paper's per-entry loss, including the exceptional factor 24. -/
def entryDepth (n p : ℕ) : ℚ :=
  -6 * (Nat.log p (34*n+2) : ℚ) - (padicValNat p 24 : ℚ)

/-- The generic pulled functional has the required entry depth once its
polynomial part has the displayed Newton data and each simple-pole residue
has the displayed local valuation. All assumptions are finite and explicit. -/
theorem tauX_depth_of_bounded_parts (n p : ℕ) [Fact p.Prime]
    (A : Polynomial ℚ) (Pl : Finset ℤ)
    (hdegree : (Apery.polyPart A Pl).natDegree ≤ 34*n+1)
    (hvalues : ∀ m ≤ 34*n+1,
      Apery.VG p ((Apery.polyPart A Pl).eval (m : ℚ))
        (-(2 * (Nat.log p (34*n+2) : ℚ))))
    (hindex : ∀ r ∈ Pl, Apery.dd r ≤ 34*n+2)
    (hresidue : ∀ r ∈ Pl, Apery.VG p (Apery.resP A Pl r)
      (-(Nat.log p (34*n+2) : ℚ))) :
    Apery.GV p (Apery.tauX A Pl) (entryDepth n p) := by
  have hτ := CustomSmall.polynomial_part_depth n p (Apery.polyPart A Pl) hdegree hvalues
  have hconstant : Apery.GV p (Polynomial.C (Apery.tau (Apery.polyPart A Pl)))
      (entryDepth n p) := by
    apply Apery.GV.C
    simpa only [entryDepth, neg_mul] using hτ
  have hpoles : Apery.GV p
      (∑ r ∈ Pl, Polynomial.C (Apery.resP A Pl r) *
        (Polynomial.C (Apery.H5 (Apery.dd r)) - Polynomial.X)) (entryDepth n p) := by
    apply Apery.GV.sum
    intro r hr
    have hlog : (0 : ℚ) ≤ Nat.log p (34*n+2) := by positivity
    have h24 : (0 : ℚ) ≤ padicValNat p 24 := by positivity
    have hh := CustomSmall.harmonic_pole_depth n p (Apery.dd r) (hindex r hr)
    have hx : Apery.GV p (Polynomial.X : Polynomial ℚ)
        (-(5 * (Nat.log p (34*n+2) : ℚ))) :=
      Apery.GV.X.mono (by nlinarith only [hlog])
    have hpoly := (Apery.GV.C hh).sub hx
    have hterm := Apery.GV.C_mul (hresidue r hr) hpoly
    apply hterm.mono
    dsimp [entryDepth]
    nlinarith only [h24]
  unfold Apery.tauX
  exact hconstant.add hpoles

/-- The already audited pullback identity transports the bounded-parts
estimate to the full rational moment functional. -/
theorem muX_depth_of_pullback_parts (n p K : ℕ) [Fact p.Prime]
    (P : Polynomial ℚ)
    (hdegree : (Apery.polyPart (Apery.pull K P) (Apery.PlK K)).natDegree ≤ 34*n+1)
    (hvalues : ∀ m ≤ 34*n+1,
      Apery.VG p ((Apery.polyPart (Apery.pull K P) (Apery.PlK K)).eval (m : ℚ))
        (-(2 * (Nat.log p (34*n+2) : ℚ))))
    (hindex : ∀ r ∈ Apery.PlK K, Apery.dd r ≤ 34*n+2)
    (hresidue : ∀ r ∈ Apery.PlK K,
      Apery.VG p (Apery.resP (Apery.pull K P) (Apery.PlK K) r)
        (-(Nat.log p (34*n+2) : ℚ))) :
    Apery.GV p (Apery.μX K P) (entryDepth n p) := by
  rw [Apery.μX_eq_tauX]
  exact tauX_depth_of_bounded_parts n p (Apery.pull K P) (Apery.PlK K)
    hdegree hvalues hindex hresidue

/-- The proposed finite matrix input. It must be proved using the actual
pullback/Newton and residue estimates, for the actual `Family.F`. -/
def EntryWitness : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ p : ℕ, p.Prime → 108*p ≤ n →
    ∃ M : Matrix (Fin (6*n)) (Fin (6*n)) (Polynomial ℚ),
      M.det = Family.F n ∧ ∀ i j, Apery.GV p (M i j) (entryDepth n p)

/-- Every coefficient of the determinant inherits the sum of the uniform
entry depths. This is independent of any choice of basis or roots. -/
theorem determinant_gauss_of_entry_depth (n p : ℕ) [Fact p.Prime]
    (M : Matrix (Fin (6*n)) (Fin (6*n)) (Polynomial ℚ))
    (hdet : M.det = Family.F n)
    (hentry : ∀ i j, Apery.GV p (M i j) (entryDepth n p)) :
    Apery.GV p (Family.F n) (((6*n : ℕ) : ℚ) * entryDepth n p) := by
  let b : ℚ := entryDepth n p
  have hd := Apery.det_GV M (fun _ => b/2) (fun _ => b/2) (fun i j => by
    convert hentry i j using 1 <;> dsimp [b] <;> ring)
  have hsum : (∑ _i : Fin (6*n), b/2) + (∑ _j : Fin (6*n), b/2) =
      (((6*n : ℕ) : ℚ) * b) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [hsum, hdet] at hd
  exact hd

/-- The normalized entry loss sums to the exact exponent used by the
existing small-prime normalizer, without dropping the factor 24. -/
theorem entryDepth_budget (n p : ℕ) :
    (((6*n : ℕ) : ℚ) * entryDepth n p) =
      -((Stage2.SmallCore.localCost n p : ℕ) : ℚ) := by
  unfold entryDepth Stage2.SmallCore.localCost
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  ring

/-- The matrix entry input gives every coefficient inequality. -/
theorem coefficients_of_entry_depth (n p : ℕ) [Fact p.Prime]
    (M : Matrix (Fin (6*n)) (Fin (6*n)) (Polynomial ℚ))
    (hdet : M.det = Family.F n)
    (hentry : ∀ i j, Apery.GV p (M i j) (entryDepth n p)) (i : ℕ) :
    (Family.F n).coeff i = 0 ∨
      -(Stage2.SmallCore.localCost n p : ℤ) ≤
        padicValRat p ((Family.F n).coeff i) := by
  have h := determinant_gauss_of_entry_depth n p M hdet hentry
  rw [entryDepth_budget] at h
  rcases h i with hz | hb
  · exact Or.inl hz
  · right
    exact_mod_cast hb

/-- The frozen small-coefficient premise follows from the explicitly named
entry construction. The entry construction itself remains unproved here. -/
theorem frozenSmall_of_entryWitness (h : EntryWitness) :
    CustomSmall.FrozenSmallCoefficientBound := by
  apply CustomSmall.frozen_coefficients_of_cost
  filter_upwards [h] with n hn
  intro p hp hcut i
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨M, hdet, hentry⟩ := hn p hp hcut
  exact coefficients_of_entry_depth n p M hdet hentry i

end
end KTheta.CustomSmallEntry
