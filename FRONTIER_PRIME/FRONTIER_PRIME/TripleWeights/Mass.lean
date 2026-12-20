import FRONTIER_PRIME.TripleWeights.Support
import FRONTIER_PRIME.TripleWeights.Price
import FRONTIER_PRIME.TripleWeights.BadHarmonic
import FRONTIER_PRIME.TripleWeights.Fiber

/-!
# Lower bound for the mass of the squarefree support

Cube the harmonic sum over integers coprime to the exceptional product.
Group the triples by the primes dividing their product. Every such support
has product at most K³, and the complete fiber bounds the restricted one.
-/

set_option autoImplicit false

noncomputable section
namespace FrontierPrime.TW

private def allowed (K m : ℕ) : Finset ℕ :=
  (Finset.Icc 1 K).filter (fun n => Nat.Coprime n m)

private def primesOfTriple (z : ℕ × ℕ × ℕ) : Finset ℕ :=
  Nat.primeFactors (z.1 * z.2.1 * z.2.2)

private def reciprocalWeight (z : ℕ × ℕ × ℕ) : ℝ :=
  (1 / (z.1 : ℝ)) * (1 / (z.2.1 : ℝ)) * (1 / (z.2.2 : ℝ))

private theorem harmonic_cube (I : Finset ℕ) :
    (∑ n ∈ I, 1 / (n : ℝ)) ^ 3 =
      ∑ z ∈ I ×ˢ (I ×ˢ I), reciprocalWeight z := by
  rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ, pow_two, mul_assoc]
  rw [Finset.sum_mul, Finset.sum_product]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_mul_sum, Finset.sum_product]
  simp only [Finset.mul_sum, reciprocalWeight, mul_assoc]

private theorem triple_support (K m : ℕ) (hm : 0 < m) :
    ∀ z ∈ allowed K m ×ˢ (allowed K m ×ˢ allowed K m),
      primesOfTriple z ∈ family m (K ^ 3) := by
  rintro ⟨x, y, z⟩ h
  obtain ⟨hx, hyz⟩ := Finset.mem_product.mp h
  obtain ⟨hy, hz⟩ := Finset.mem_product.mp hyz
  obtain ⟨ix, cx⟩ := Finset.mem_filter.mp hx
  obtain ⟨iy, cy⟩ := Finset.mem_filter.mp hy
  obtain ⟨iz, cz⟩ := Finset.mem_filter.mp hz
  obtain ⟨px, bx⟩ := Finset.mem_Icc.mp ix
  obtain ⟨py, y_le⟩ := Finset.mem_Icc.mp iy
  obtain ⟨pz, bz⟩ := Finset.mem_Icc.mp iz
  have hpos : 0 < x * y * z := Nat.mul_pos (Nat.mul_pos px py) pz
  have hcop : Nat.Coprime (x * y * z) m := (cx.mul_left cy).mul_left cz
  have hdis := (Nat.disjoint_primeFactors hpos.ne' hm.ne').mpr hcop
  change (x * y * z).primeFactors ∈ family m (K ^ 3)
  refine mem_family.mpr ⟨?_, ?_⟩
  · intro p hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    exact ⟨hprime, fun hpm => Finset.disjoint_left.mp hdis hp
      (Nat.mem_primeFactors.mpr ⟨hprime, hpm, hm.ne'⟩)⟩
  · have hsize : x * y * z ≤ K ^ 3 := by
      rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ, pow_two]
      exact Nat.mul_le_mul (Nat.mul_le_mul bx y_le) bz
    exact (Nat.le_of_dvd hpos (Nat.prod_primeFactors_dvd _)).trans hsize

private theorem allowed_cube_le_total (K m : ℕ) (hm : 0 < m) (h6 : 6 ∣ m) :
    (∑ n ∈ allowed K m, 1 / (n : ℝ)) ^ 3 ≤ total m (K ^ 3) := by
  let I := allowed K m
  have sub : I ⊆ Finset.Icc 1 K := fun _ h => (Finset.mem_filter.mp h).1
  calc
    _ = ∑ z ∈ I ×ˢ (I ×ˢ I), reciprocalWeight z := harmonic_cube I
    _ = ∑ s ∈ family m (K ^ 3), ∑ z ∈ (I ×ˢ (I ×ˢ I)).filter
          (fun z => primesOfTriple z = s), reciprocalWeight z := by
      symm
      exact Finset.sum_fiberwise_of_maps_to (triple_support K m hm) reciprocalWeight
    _ ≤ total m (K ^ 3) := by
      unfold total
      refine Finset.sum_le_sum fun s hs => ?_
      have good := (mem_family.mp hs).1
      refine le_trans ?_ (fiber_le K s fun p hp => ⟨(good p hp).1, good.large h6 p hp⟩)
      unfold reciprocalWeight primesOfTriple
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (by intros; positivity)
      intro z hz
      obtain ⟨hz', he⟩ := Finset.mem_filter.mp hz
      obtain ⟨hx, hyz⟩ := Finset.mem_product.mp hz'
      obtain ⟨hy, hz''⟩ := Finset.mem_product.mp hyz
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨sub hx, Finset.mem_product.mpr ⟨sub hy, sub hz''⟩⟩, he⟩

theorem mass_bound (a b K : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) (hK : 1 ≤ K) :
    Real.log ((K : ℝ) + 1) ^ 3 ≤ 27 * U a * U b * total (6 * a * b * (b + 1)) (K ^ 3) := by
  let m := 6 * a * b * (b + 1)
  have hm : 0 < m := by
    have ha' : 0 < a := by omega
    have hb' : 0 < b := by omega
    dsimp only [m]
    positivity
  have h6 : 6 ∣ m := by
    refine ⟨a * b * (b + 1), ?_⟩
    dsimp only [m]
    ring
  have hk : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hlog : 0 ≤ Real.log ((K : ℝ) + 1) := Real.log_nonneg (by linarith)
  have hsum : 0 ≤ ∑ n ∈ allowed K m, 1 / (n : ℝ) :=
    Finset.sum_nonneg fun _ _ => by positivity
  calc
    _ ≤ (((m : ℝ) / (m.totient : ℝ)) * ∑ n ∈ allowed K m, 1 / (n : ℝ)) ^ 3 :=
      pow_le_pow_left₀ hlog (bad_harmonic K m hm) 3
    _ = ((m : ℝ) / (m.totient : ℝ)) ^ 3 * (∑ n ∈ allowed K m, 1 / (n : ℝ)) ^ 3 :=
      mul_pow _ _ _
    _ ≤ _ := mul_le_mul (bad_price a b ha hb) (allowed_cube_le_total K m hm h6)
      (pow_nonneg hsum 3) (mul_nonneg (mul_nonneg (by norm_num) (U_nonneg a)) (U_nonneg b))

end FrontierPrime.TW
end
