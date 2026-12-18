import PreLean.Spine.Admission.PAHVROrbit
import PreLean.Spine.Admission.PAHVRGeometric
import PreLean.Spine.Admission.PAHVRPadding
import PreLean.Spine.Admission.PRank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# An explicit block of powers of a single prime

Translation in the exponent acts linearly on a chart closed under lower
logarithmic orders. A full dimension of consecutive zero measurements
forces all subsequent rows to vanish. A5 then separates the coordinates.
-/

noncomputable section

namespace Secondgen.Admission

/-- Zero-based Dirichlet index of the j-th power in the block after b. -/
def powerAtomIndex (a b j : ℕ) : ℕ := a ^ (b + j + 1) - 1

theorem powerAtomIndex_succ {a : ℕ} (ha : 1 < a) (b j : ℕ) :
    powerAtomIndex a b j + 1 = a ^ (b + j + 1) :=
  Nat.sub_add_cancel (one_le_pow₀ ha.le)

theorem powerAtomIndex_injective {a : ℕ} (ha : 1 < a) (b : ℕ) :
    Function.Injective (powerAtomIndex a b) := by
  intro i j h
  have he := congrArg (fun n : ℕ => n + 1) h
  simp only [powerAtomIndex_succ ha] at he
  have := (pow_right_strictMono₀ ha).injective he
  omega

variable {J : Finset Index}

private def rowPair (v : J → ℝ) : (J → ℝ) →ₗ[ℝ] ℝ where
  toFun w := ∑ i : J, v i * w i
  map_add' x y := by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c w := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem gp_power_block_separation (hc : JetClosed J) {a : ℕ} (ha : 1 < a) (b : ℕ)
    (v : J → ℝ) (hz : ∀ j : Fin J.card,
      (∑ i : J, v i * GP.feature i.val.1 i.val.2 (powerAtomIndex a b j.val)) = 0) :
    v = 0 := by
  obtain ⟨A, hA⟩ := gpPowerRow_step J hc a ha
  let u (j : ℕ) := gpPowerRow J a (b + j)
  have hu (j : ℕ) : u (j + 1) = A (u j) := by
    unfold u
    rw [← Nat.add_assoc, hA]
  have hprefix (j : ℕ) (hj : j < Fintype.card ↥J) : rowPair v (u j) = 0 :=
    hz ⟨j, by simpa only [Fintype.card_coe] using hj⟩
  have hall := orbit_zero_of_prefix A u hu (rowPair v) hprefix
  let c (i : Index) := if hi : i ∈ J then v ⟨i, hi⟩ else 0
  let f (j : ℕ) := a ^ (b + j + 1)
  have hf : Function.Injective f := by
    intro i j he
    exact powerAtomIndex_injective ha b (congrArg (fun n : ℕ => n - 1) he)
  have hsep : ∀ i ∈ J, c i = 0 := by
    apply gp_separation_on J c (Set.range f) (Set.infinite_range_of_injective hf)
    intro n hn
    obtain ⟨j, hj⟩ := hn
    have he : powerAtomIndex a b j = n :=
      Nat.add_right_cancel ((powerAtomIndex_succ ha b j).trans hj)
    rw [← he, ← J.sum_attach]
    have hc' (i : J) : c i = v i := by simp [c, i.property]
    simp only [hc']
    exact hall j
  funext i
  simpa [c, i.property] using hsep i i.property

/-- The measured rows include both the von Mangoldt and the GP weights. -/
def ahvrPowerMap (J : Finset Index) (a b : ℕ) : (J → ℂ) →ₗ[ℂ] (Fin J.card → ℂ) where
  toFun v j :=
    let n := powerAtomIndex a b j.val
    (ArithmeticFunction.vonMangoldt (n + 1) : ℂ) * (GP.weight n : ℂ) *
      (∑ i : J, v i * (GP.feature i.val.1 i.val.2 n : ℂ))
  map_add' v w := by
    funext j
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]
  map_smul' c v := by
    funext j
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, ← Finset.mul_sum]
    ac_rfl

theorem ahvrPowerMap_injective (hc : JetClosed J) {a : ℕ} (ha : Nat.Prime a) (b : ℕ) :
    Function.Injective (ahvrPowerMap J a b) := by
  intro x y he
  let v := x - y
  have hv : ahvrPowerMap J a b v = 0 := by rw [show v = x - y from rfl, map_sub, he, sub_self]
  have hrow (j : Fin J.card) :
      (∑ i : J, v i * (GP.feature i.val.1 i.val.2 (powerAtomIndex a b j.val) : ℂ)) = 0 := by
    let n := powerAtomIndex a b j.val
    have hp : IsPrimePow (n + 1) := by
      rw [show n + 1 = a ^ (b + j.val + 1) from powerAtomIndex_succ ha.one_lt b j.val]
      exact ha.isPrimePow.pow (Nat.succ_ne_zero _)
    have hw : (ArithmeticFunction.vonMangoldt (n + 1) : ℂ) * (GP.weight n : ℂ) ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr (ArithmeticFunction.vonMangoldt_ne_zero_iff.mpr hp))
        (Complex.ofReal_ne_zero.mpr (GP.weight_pos n).ne')
    exact (mul_eq_zero.mp (show (ArithmeticFunction.vonMangoldt (n + 1) : ℂ) *
      (GP.weight n : ℂ) * (∑ i : J, v i * (GP.feature i.val.1 i.val.2 n : ℂ)) = 0
      from congrFun hv j)).resolve_left hw
  have hr := gp_power_block_separation hc ha.one_lt b (fun i => (v i).re) fun j => by
    simpa only [Complex.re_sum, Complex.re_mul_ofReal, Complex.zero_re] using
      congrArg Complex.re (hrow j)
  have hi := gp_power_block_separation hc ha.one_lt b (fun i => (v i).im) fun j => by
    simpa only [Complex.im_sum, Complex.im_mul_ofReal, Complex.zero_im] using
      congrArg Complex.im (hrow j)
  apply sub_eq_zero.mp
  funext i
  exact Complex.ext (congrFun hr i) (congrFun hi i)

/-- The inverse exists for any prime and any starting exponent, including
the empty chart. The square matrix is specified independently of p. -/
def ahvrPowerEquiv (hc : JetClosed J) {a : ℕ} (ha : Nat.Prime a) (b : ℕ) :
    (J → ℂ) ≃ₗ[ℂ] (Fin J.card → ℂ) :=
  LinearEquiv.ofBijective (ahvrPowerMap J a b)
    ⟨ahvrPowerMap_injective hc ha b,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := ahvrPowerMap J a b) (by
        simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe,
          Fintype.card_fin])).mp (ahvrPowerMap_injective hc ha b)⟩

end Secondgen.Admission
