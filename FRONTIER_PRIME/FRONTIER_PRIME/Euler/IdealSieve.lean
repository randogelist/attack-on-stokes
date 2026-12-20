import FRONTIER_PRIME.Euler.IdealSeries
import Mathlib.Analysis.Normed.Group.Tannery

/-! Removing finitely many prime ideal factors from the ideal Dirichlet series.
An arbitrary net of finite sets that eventually includes each prime suffices.
No monotonicity of the net or nonvanishing hypothesis on the zeta value is needed. -/

noncomputable section
namespace FrontierPrime.EP
open Filter NumberField
open scoped Classical Topology
set_option autoImplicit false

variable (K : Type) [Field K] [NumberField K]

def sieve (z : ℂ) (T : Finset (Ideal (𝓞 K))) (I : Ideal (𝓞 K)) : ℂ :=
  if ∀ P ∈ T, ¬ P ∣ I then weight K z I else 0

theorem sieve_mul (z : ℂ) {T : Finset (Ideal (𝓞 K))}
    (hT : ∀ Q ∈ T, Prime Q) {P : Ideal (𝓞 K)} (hP : Prime P) (hPT : P ∉ T)
    (I : Ideal (𝓞 K)) :
    sieve K z T (P * I) = weight K z P * sieve K z T I := by
  have hfree : (∀ Q ∈ T, ¬ Q ∣ P * I) ↔ (∀ Q ∈ T, ¬ Q ∣ I) := by
    constructor
    · exact fun h Q hQ hd => h Q hQ (dvd_mul_of_dvd_right hd P)
    · intro h Q hQ hd
      rcases (hT Q hQ).dvd_or_dvd hd with hdP | hdI
      · have he := (prime_dvd_prime_iff_eq (hT Q hQ) hP).mp hdP
        exact hPT (he ▸ hQ)
      · exact h Q hQ hdI
  unfold sieve
  by_cases h : ∀ Q ∈ T, ¬ Q ∣ I
  · rw [if_pos (hfree.mpr h), if_pos h, weight_mul K z P I]
  · rw [if_neg (mt hfree.mp h), if_neg h, mul_zero]

theorem hasSum_sieve_insert {z A : ℂ} {T : Finset (Ideal (𝓞 K))}
    (hT : ∀ Q ∈ T, Prime Q) {P : Ideal (𝓞 K)} (hP : Prime P) (hPT : P ∉ T)
    (hs : HasSum (sieve K z T) A) :
    HasSum (sieve K z (insert P T)) ((1 - weight K z P) * A) := by
  let g : Ideal (𝓞 K) → ℂ := fun I => if P ∣ I then sieve K z T I else 0
  have hzero : ∀ I, I ∉ Set.range (fun J => P * J) → g I = 0 := by
    intro I hI
    have hnd : ¬ P ∣ I := by
      rintro ⟨J, hJ⟩
      exact hI ⟨J, hJ.symm⟩
    exact if_neg hnd
  have hg : HasSum g (weight K z P * A) := by
    refine (Function.Injective.hasSum_iff (g := fun I => P * I) (f := g)
      (mul_right_injective₀ hP.ne_zero) hzero).mp ?_
    refine (hs.mul_left (weight K z P)).congr_fun ?_
    intro I
    change (if P ∣ P * I then sieve K z T (P * I) else 0) = _
    rw [if_pos (dvd_mul_right P I), sieve_mul K z hT hP hPT]
  rw [sub_mul, one_mul]
  refine (hs.sub hg).congr_fun ?_
  intro I
  by_cases hd : P ∣ I
  · have hn : ¬ (∀ Q ∈ insert P T, ¬ Q ∣ I) :=
      fun h => h P (Finset.mem_insert_self P T) hd
    simp only [g, if_pos hd, sub_self, sieve, if_neg hn]
  · have hf : (∀ Q ∈ insert P T, ¬ Q ∣ I) ↔ (∀ Q ∈ T, ¬ Q ∣ I) := by
      rw [Finset.forall_mem_insert]
      exact ⟨fun h => h.2, fun h => ⟨hd, h⟩⟩
    simp only [g, if_neg hd, sub_zero, sieve, hf]

theorem hasSum_sieve {z : ℂ} (hz : 1 < z.re) (T : Finset (Ideal (𝓞 K)))
    (hT : ∀ P ∈ T, Prime P) :
    HasSum (sieve K z T) ((∏ P ∈ T, (1 - weight K z P)) * dedekindZeta K z) := by
  induction T using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, one_mul]
    refine (hasSum_weight K hz).congr_fun ?_
    intro I
    simp [sieve]
  | @insert P T hPT ih =>
    have hP := hT P (Finset.mem_insert_self P T)
    have hT' : ∀ Q ∈ T, Prime Q := fun Q hQ => hT Q (Finset.mem_insert_of_mem hQ)
    rw [Finset.prod_insert hPT, mul_assoc]
    exact hasSum_sieve_insert K hT' hP hPT (ih hT')

variable {ι : Type*} {l : Filter ι}

private theorem sieve_pointwise (z : ℂ) (T : ι → Finset (Ideal (𝓞 K)))
    (hT : ∀ i, ∀ P ∈ T i, Prime P)
    (hex : ∀ P : Ideal (𝓞 K), Prime P → ∀ᶠ i in l, P ∈ T i) (I : Ideal (𝓞 K)) :
    Tendsto (fun i => sieve K z (T i) I) l (𝓝 (if I = 1 then weight K z I else 0)) := by
  refine tendsto_const_nhds.congr' ?_
  by_cases hI : I = 1
  · subst I
    refine Eventually.of_forall fun i => ?_
    have hfree : ∀ P ∈ T i, ¬ P ∣ 1 :=
      fun P hP => (hT i P hP).not_dvd_one
    simp only [sieve, if_pos hfree, if_pos (show (1 : Ideal (𝓞 K)) = 1 from rfl)]
  by_cases h0 : I = 0
  · subst I
    exact Eventually.of_forall fun i => by simp [sieve, weight_zero K z]
  have hnu : ¬ IsUnit I := fun h => hI (isUnit_iff_eq_one.mp h)
  obtain ⟨P, hirr, hd⟩ := WfDvdMonoid.exists_irreducible_factor hnu h0
  have hP : Prime P := UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr
  filter_upwards [hex P hP] with i hi
  have hn : ¬ (∀ Q ∈ T i, ¬ Q ∣ I) := fun h => h P hi hd
  simp only [sieve, if_neg hn, if_neg hI]

theorem tendsto_sieve {z : ℂ} (hz : 1 < z.re) (T : ι → Finset (Ideal (𝓞 K)))
    (hT : ∀ i, ∀ P ∈ T i, Prime P)
    (hex : ∀ P : Ideal (𝓞 K), Prime P → ∀ᶠ i in l, P ∈ T i) :
    Tendsto (fun i => (∏ P ∈ T i, (1 - weight K z P)) * dedekindZeta K z) l (𝓝 1) := by
  have hb : ∀ᶠ i in l, ∀ I, ‖sieve K z (T i) I‖ ≤ ‖weight K z I‖ := by
    refine Eventually.of_forall fun i I => ?_
    unfold sieve
    split
    · exact le_rfl
    · rw [norm_zero]
      exact norm_nonneg _
  have ht := tendsto_tsum_of_dominated_convergence
    (f := fun i => sieve K z (T i)) (g := fun I => if I = 1 then weight K z I else 0)
    (hasSum_weight K hz).summable.norm (sieve_pointwise K z T hT hex) hb
  rw [tsum_ite_eq, weight_one K z] at ht
  exact ht.congr' (Eventually.of_forall fun i => (hasSum_sieve K hz (T i) (hT i)).tsum_eq)

/-- Inverting the partial products uses only eventual nonvanishing of the
sieved sums, since those sums converge to one. -/
theorem tendsto_inv_prod {z : ℂ} (hz : 1 < z.re) (T : ι → Finset (Ideal (𝓞 K)))
    (hT : ∀ i, ∀ P ∈ T i, Prime P)
    (hex : ∀ P : Ideal (𝓞 K), Prime P → ∀ᶠ i in l, P ∈ T i) :
    Tendsto (fun i => (∏ P ∈ T i, (1 - weight K z P))⁻¹) l (𝓝 (dedekindZeta K z)) := by
  have ht := tendsto_sieve K hz T hT hex
  have hd := (tendsto_const_nhds (x := dedekindZeta K z)).div ht one_ne_zero
  rw [div_one] at hd
  refine hd.congr' ?_
  filter_upwards [ht.eventually_ne one_ne_zero] with i hi
  have hne : dedekindZeta K z ≠ 0 := (mul_ne_zero_iff.mp hi).2
  change dedekindZeta K z / ((∏ P ∈ T i, (1 - weight K z P)) * dedekindZeta K z) = _
  rw [div_eq_mul_inv, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]

end FrontierPrime.EP
end
