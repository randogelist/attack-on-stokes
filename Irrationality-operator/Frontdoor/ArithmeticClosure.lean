import Frontdoor.Certificates
import Frontdoor.IntegerWitness

/-!
# Elementary assembly from the FRONTDOOR arithmetic certificate

The certificate's seven fields package the arithmetic inputs. The proof bodies
here show that the integer residual and explicit alphabet facts imply the
required outputs. Native work-check status is recorded separately in
`FRONTDOOR_ADMISSION.json`.
-/

namespace NumberTheory.Frontdoor

theorem endpoint_zero_of_arithmetic {b : ℕ} (a : ArithmeticCertificate b) :
    H b 0 = T b := by
  unfold H T
  congr 1
  ext c
  simp only [Set.mem_setOf_eq, Admissible, a.alphabet_zero]

theorem endpoint_one_of_arithmetic {b : ℕ} (a : ArithmeticCertificate b) :
    H b 1 = Hfull b := by
  unfold H Hfull
  congr 1
  ext c
  simp only [Set.mem_setOf_eq, Admissible, a.alphabet_one]

theorem nested_of_arithmetic {b : ℕ} (a : ArithmeticCertificate b) :
    ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ 1 → H b s ⊆ H b t := by
  intro s t hs hst ht x hx
  rcases hx with ⟨c, hc, hcx⟩
  refine ⟨c, ?_, hcx⟩
  intro j
  exact ⟨(hc j).1, (hc j).2.trans (a.alphabet_mono s t hs hst ht j)⟩

theorem anchor_of_arithmetic {b : ℕ} (a : ArithmeticCertificate b) :
    ∀ s : ℝ, 0 ≤ s → s ≤ 1 → alpha b ∈ H b s := by
  intro s hs ht
  refine ⟨fun _ => 1, ?_, a.anchor_value⟩
  intro j
  exact ⟨le_rfl, (by decide : (1 : ℕ) ≤ 2).trans (a.alphabet_two s hs ht j)⟩

theorem witness_of_arithmetic {b : ℕ} (a : ArithmeticCertificate b)
    (s : ℝ) (hs : 0 ≤ s) (ht : s ≤ 1) {x : ℝ} (hx : x ∈ H b s) :
    QuadraticWitness x := by
  rcases hx with ⟨c, hc, rfl⟩
  refine ⟨fun n => (prefixNum b c n : ℤ), fun n => (denom b n : ℤ), ?_⟩
  intro n
  simpa only [Int.cast_natCast] using a.residual s hs ht c hc n

theorem location_irrational_of_arithmetic {b : ℕ}
    (a : ArithmeticCertificate b) :
    ∀ s : ℝ, 0 ≤ s → s ≤ 1 → ∀ x ∈ H b s,
      x ∈ Set.Ioo (1 / ((b : ℝ) + 1)) (1 / (b : ℝ)) ∧ Irrational x := by
  intro s hs ht x hx
  have hirr : Irrational x :=
    irrational_of_quadraticWitness (witness_of_arithmetic a s hs ht hx)
  rcases hx with ⟨c, hc, rfl⟩
  exact ⟨a.localized s hs ht c hc, hirr⟩

end NumberTheory.Frontdoor
