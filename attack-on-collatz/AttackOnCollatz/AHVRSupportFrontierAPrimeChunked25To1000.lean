import AttackOnCollatz.AHVRSupportFrontierAPrimeInterval27

set_option autoImplicit false
noncomputable section

namespace AttackOnCollatz

/-!
# Indexed 25-wide assembly through cutoff 1000

For `j < 40`, chunk `j` is the closed interval
`[25*j + 1, 25*(j+1)]`.  Every positive integer at most 1000 belongs to the
chunk indexed by `(p-1)/25`.
-/

/-- Lower endpoint of the `j`-th 25-wide chunk. -/
def frontierAPrimeChunk25Lower (j : ℕ) : ℕ := 25 * j + 1

/-- Upper endpoint of the `j`-th 25-wide chunk. -/
def frontierAPrimeChunk25Upper (j : ℕ) : ℕ := 25 * (j + 1)

/-- Uniform fuel for the cutoff-1000 chunk family. -/
def frontierAPrimeChunk25Fuel : ℕ := 200

/-- Boolean checker attached to chunk `j`. -/
def frontierAPrimeChunk25Check (j : ℕ) : Bool :=
  frontierAGeneratedPrimeIntervalCheck27
    (frontierAPrimeChunk25Lower j)
    (frontierAPrimeChunk25Upper j)
    frontierAPrimeChunk25Fuel

/-- One checked family of all forty chunks through 1000. -/
structure FrontierAPrimeChunked25To1000Witness27 where
  checked : ∀ j : ℕ, j < 40 → frontierAPrimeChunk25Check j = true

namespace FrontierAPrimeChunked25To1000Witness27

/-- Every prime through 1000 reaches one from the indexed chunk family. -/
theorem reachesOne
    (W : FrontierAPrimeChunked25To1000Witness27)
    {p : ℕ} (hp : Nat.Prime p) (hpLe : p ≤ 1000) : ReachesOne p := by
  by_cases hp2 : p = 2
  · subst p
    exact ⟨1, by norm_num [iterate, step]⟩
  · have hpgt : 2 < p := by
      have hpge : 2 ≤ p := hp.two_le
      omega
    let j : ℕ := (p - 1) / 25
    have hmod : (p - 1) % 25 < 25 := Nat.mod_lt _ (by omega)
    have hdecomp : (p - 1) % 25 + 25 * j = p - 1 := by
      simpa [j, Nat.mul_comm] using Nat.mod_add_div (p - 1) 25
    have hj : j < 40 := by
      omega
    have hLower : frontierAPrimeChunk25Lower j ≤ p := by
      unfold frontierAPrimeChunk25Lower
      omega
    have hUpper : p ≤ frontierAPrimeChunk25Upper j := by
      unfold frontierAPrimeChunk25Upper
      omega
    exact frontierAPrime_reaches_one_of_intervalCheck
      (W.checked j hj) hp hpgt hLower hUpper

end FrontierAPrimeChunked25To1000Witness27

/-- Public formal closure from forty independently checked 25-wide chunks. -/
theorem FRONTIER_A_PRIME_CUTOFF_1000_OF_CHUNKED_25_WITNESS
    (W : FrontierAPrimeChunked25To1000Witness27) :
    ∀ p : ℕ, Nat.Prime p → p ≤ 1000 → ReachesOne p := by
  intro p hp hpLe
  exact W.reachesOne hp hpLe

end AttackOnCollatz
