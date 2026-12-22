import URHCXSpine.Spine.IntegerTransfer

/-!
Prime-only expansion of the integer product. This smaller sufficient input
to SplitRemainder asks for a per-sample error bound, uniform up to M.
The hinge uses natural subtraction, so p ≥ m^4 contributes zero.
-/

set_option autoImplicit false
noncomputable section
namespace URHCXSpine
open Filter

def splitSet (S : ℕ → Prop) (M : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (M ^ 4)).filter (fun p => Nat.Prime p ∧ S p)

def splitLogSlice (S : ℕ → Prop) (d M m : ℕ) : ℝ :=
  ∑ p ∈ splitSet S M, (d : ℝ) * (((m ^ 4 - p : ℕ) : ℝ) * Real.log (p : ℝ))

theorem log_degreeProduct (S : ℕ → Prop) (d M : ℕ) :
    Real.log (degreeProduct S d M : ℝ) =
      ∑ m ∈ Finset.Icc 1 M, splitLogSlice S d M m := by
  classical
  have hn : ∀ p ∈ splitSet S M, ((p ^ w M p : ℕ) : ℝ) ≠ 0 := by
    intro p hp
    have hprime : Nat.Prime p := (Finset.mem_filter.mp hp).2.1
    have hpos : 0 < p ^ w M p := pow_pos hprime.pos _
    exact_mod_cast hpos.ne'
  change Real.log (((∏ p ∈ splitSet S M, p ^ w M p) ^ d : ℕ) : ℝ) = _
  rw [Nat.cast_pow, Real.log_pow, Nat.cast_prod, Real.log_prod hn]
  simp only [Nat.cast_pow, Real.log_pow, w, Nat.cast_sum, Finset.sum_mul, Finset.mul_sum,
    splitLogSlice]
  rw [Finset.sum_comm]

def TowerData.primeTerm (T : TowerData) (j M m : ℕ) : ℝ :=
  splitLogSlice (T.fieldSplit j) (T.fieldDegree j) M m +
    splitLogSlice (T.abSplit (j+1)) (T.abDegree (j+1)) M m -
    (splitLogSlice (T.fieldSplit (j+1)) (T.fieldDegree (j+1)) M m +
     splitLogSlice (T.abSplit j) (T.abDegree j) M m)

private theorem log_pair (S R : ℕ → Prop) (d e M : ℕ) :
    Real.log ((degreeProduct S d M * degreeProduct R e M : ℕ) : ℝ) =
      (∑ m ∈ Finset.Icc 1 M, splitLogSlice S d M m) +
      (∑ m ∈ Finset.Icc 1 M, splitLogSlice R e M m) := by
  have hp : (0 : ℝ) < degreeProduct S d M := by exact_mod_cast degreeProduct_pos S d M
  have hq : (0 : ℝ) < degreeProduct R e M := by exact_mod_cast degreeProduct_pos R e M
  rw [Nat.cast_mul, Real.log_mul hp.ne' hq.ne', log_degreeProduct, log_degreeProduct]

theorem tower_logRatio (T : TowerData) (j M : ℕ) :
    logRatio (T.left j) (T.right j) M = ∑ m ∈ Finset.Icc 1 M, T.primeTerm j M m := by
  simp only [logRatio, TowerData.left, TowerData.right, log_pair, TowerData.primeTerm,
    Finset.sum_sub_distrib, Finset.sum_add_distrib]

/-- An independent arithmetic estimate for the terms omitted by counting
only completely split primes. The m^4 weight has already been included. -/
def LocalTail (T : TowerData) (j : ℕ) (D : ℝ → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ A : ℝ, 0 < A ∧ ∀ᶠ M : ℕ in atTop,
    ∀ m ∈ Finset.Icc 1 M,
      |(m : ℝ)^4 * D ((m : ℝ)^4) - T.primeTerm j M m| ≤
        A * (M : ℝ) ^ ((6 : ℝ) + δ)

theorem remainder_of_local {T : TowerData} {j : ℕ} {D : ℝ → ℝ}
    (tail : LocalTail T j D) : SplitRemainder D (T.left j) (T.right j) := by
  intro δ hd
  obtain ⟨A, ha, e⟩ := tail δ hd
  refine ⟨A, ha, ?_⟩
  filter_upwards [e, eventually_ge_atTop (1 : ℕ)] with M h hm
  have pos : 0 < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  rw [sampleSum, tower_logRatio, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum h).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
  have scale : (M : ℝ) ^ ((7 : ℝ) + δ) = (M : ℝ) * (M : ℝ) ^ ((6 : ℝ) + δ) := by
    rw [show (7 : ℝ) + δ = 1 + (6 + δ) by ring, Real.rpow_add pos, Real.rpow_one]
  rw [scale]
  exact le_of_eq (by ring)

end URHCXSpine
end
