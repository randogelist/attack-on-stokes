import Integrate
import Walk
import Weighted

/-! Zero extension, the step set, and the two products in a fixed window. -/
noncomputable section
namespace Peng.Cert
open Finset Function Real
open scoped Classical

def liftZ (N : ℕ) (Z : ℕ → ℝ) (i : ℤ) := if 1 ≤ i ∧ i ≤ N then Z i.toNat else 0

def asInts (N : ℕ) : Finset ℤ := (Icc 1 N).image (fun i : ℕ => (i:ℤ))

lemma asInts_mem {N : ℕ} {i : ℤ} : i ∈ asInts N ↔ 1 ≤ i ∧ i ≤ N := by
  constructor
  · intro h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    have := mem_Icc.mp hj
    omega
  · intro h
    exact mem_image.mpr ⟨i.toNat,mem_Icc.mpr (by omega),by omega⟩

lemma liftZ_support (N : ℕ) (Z : ℕ → ℝ) : support (liftZ N Z) ⊆ ↑(asInts N) := by
  intro i hi
  rw [mem_support,liftZ] at hi
  exact asInts_mem.mpr (by split at hi <;> simp_all)

lemma liftZ_finite (N : ℕ) (Z : ℕ → ℝ) : HasFiniteSupport (liftZ N Z) :=
  (asInts N).finite_toSet.subset (liftZ_support N Z)

lemma liftZ_nn (N : ℕ) {Z : ℕ → ℝ} (hz : ∀ i, 0 ≤ Z i) (i : ℤ) :
    0 ≤ liftZ N Z i := by
  unfold liftZ
  split
  · exact hz _
  · exact le_rfl

lemma liftZ_cast {N : ℕ} {Z : ℕ → ℝ} (cut : ∀ i, N < i → Z i = 0)
    {i : ℕ} (hi : 1 ≤ i) : liftZ N Z i = Z i := by
  unfold liftZ
  split
  · simp
  · exact (cut _ (by omega)).symm

lemma corr_shift {N : ℕ} {Z : ℕ → ℝ} (cut : ∀ i, N < i → Z i = 0) (a : ℕ) :
    autocorr (liftZ N Z) a = ∑ b ∈ Icc 1 N, Z b * Z (a+b) := by
  let f := fun i : ℤ => liftZ N Z i * liftZ N Z (i+a)
  have he : support f ⊆ ↑(asInts N) := by
    intro i hi
    exact liftZ_support N Z (show i ∈ support (liftZ N Z) from
      fun hz => hi (by simp [f,hz]))
  change (∑ᶠ i, f i) = _
  rw [finsum_eq_sum_of_support_subset f he, asInts, sum_image (by
    intro i _ j _ h; exact Int.ofNat_injective h)]
  refine sum_congr rfl fun b hb => ?_
  have hi := (mem_Icc.mp hb).1
  unfold f
  rw [liftZ_cast cut hi, ← Nat.cast_add, liftZ_cast cut (by omega : 1 ≤ b+a),
    Nat.add_comm]

def indices (N : ℕ) (q : ℝ) : Finset ℕ :=
  (Icc 1 N).filter (fun i => q ∈ band (-Real.log i))

lemma indices_pos {N : ℕ} {q : ℝ} {a : ℕ} (ha : a ∈ indices N q) : 0 < a :=
  (mem_Icc.mp (mem_filter.mp ha).1).1

lemma indices_double {N : ℕ} {q : ℝ} {a b : ℕ} (ha : a ∈ indices N q)
    (hb : b ∈ indices N q) : a < b+b := by
  have hp := indices_pos ha
  have hp' := indices_pos hb
  have h1 := (Set.mem_Ioc.mp (mem_filter.mp ha).2).2
  have h2 := (Set.mem_Ioc.mp (mem_filter.mp hb).2).1
  have hu : Real.log a < Real.log (2*(b:ℝ)) := by
    rw [Real.log_mul (by norm_num) (by positivity)]
    change Real.log a < ell + _
    linarith only [h1,h2]
  have hv := (Real.log_lt_log_iff (by positivity) (by positivity)).mp hu
  rw [two_mul] at hv
  exact_mod_cast hv

lemma sum_hits (N : ℕ) (q : ℝ) (F : ℕ → ℝ) :
    (∑ i ∈ Icc 1 N, hit i q * F i) = ∑ i ∈ indices N q, F i := by
  unfold indices
  rw [sum_filter]
  exact sum_congr rfl fun i _ => by
    by_cases h : q ∈ band (-Real.log i) <;> simp [hit,mark,h]

end Peng.Cert
