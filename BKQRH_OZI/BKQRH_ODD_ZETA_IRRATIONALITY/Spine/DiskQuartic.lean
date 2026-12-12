import BKQRH_ODD_ZETA_IRRATIONALITY.Spine.DiskEulerMaclaurin

/-!
# Exact Taylor coefficients of the two comparison quartics

The factorial in the derivative of each monomial cancels the reciprocal
factorial in `diskCoeff`. The table therefore applies at every index, with
zero coefficients starting at index five.
-/

noncomputable section
namespace BKQ

/-- Sum of the five coefficient indicators, one for each monomial. -/
def emQuartic (c0 c1 c2 c3 c4 : ℂ) (n : ℕ) : ℂ :=
  (if n = 0 then c0 else 0) + (if n = 1 then c1 else 0) +
  (if n = 2 then c2 else 0) + (if n = 3 then c3 else 0) + (if n = 4 then c4 else 0)

def emACoeff (n : ℕ) : ℂ :=
  emQuartic
    ((⟨123345, 28618⟩ : ℂ) / 1000000)
    ((⟨688090, 81694⟩ : ℂ) / 1000000)
    ((⟨-271510, -87139⟩ : ℂ) / 1000000)
    ((⟨70233, 42412⟩ : ℂ) / 1000000)
    ((⟨-12835, -13508⟩ : ℂ) / 1000000) n

def emJCoeff (n : ℕ) : ℂ :=
  emQuartic
    ((⟨1044326, 228622⟩ : ℂ) / 1000000)
    ((⟨-813382, -375688⟩ : ℂ) / 1000000)
    ((⟨304401, 251085⟩ : ℂ) / 1000000)
    ((⟨-67997, -101331⟩ : ℂ) / 1000000)
    ((⟨8093, 28633⟩ : ℂ) / 1000000) n

private theorem emCoeff_monomial (c : ℂ) (m n : ℕ) :
    diskCoeff (fun z => c * z ^ m) n = if n = m then c else 0 := by
  rw [diskCoeff, iteratedDeriv_const_mul_field c (fun z : ℂ => z ^ m),
    iteratedDeriv_fun_pow_zero]
  by_cases h : n = m
  · subst n
    have hf : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
    simp only [if_pos (rfl : m = m)]
    rw [mul_left_comm, inv_mul_cancel₀ hf, mul_one]
  · simp [h]

private theorem emCoeff_add (n : ℕ) {f g : ℂ → ℂ}
    (hf : ContDiffAt ℂ n f 0) (hg : ContDiffAt ℂ n g 0) :
    diskCoeff (fun z => f z + g z) n = diskCoeff f n + diskCoeff g n := by
  unfold diskCoeff
  rw [iteratedDeriv_fun_add hf hg, mul_add]

theorem diskCoeff_quartic (c0 c1 c2 c3 c4 : ℂ) (n : ℕ) :
    diskCoeff (fun z => c0 + c1 * z + c2 * z ^ 2 + c3 * z ^ 3 + c4 * z ^ 4) n =
      emQuartic c0 c1 c2 c3 c4 n := by
  have h0 : ContDiffAt ℂ n (fun z : ℂ => c0 * z ^ 0) 0 := by fun_prop
  have h1 : ContDiffAt ℂ n (fun z : ℂ => c1 * z ^ 1) 0 := by fun_prop
  have h2 : ContDiffAt ℂ n (fun z : ℂ => c2 * z ^ 2) 0 := by fun_prop
  have h3 : ContDiffAt ℂ n (fun z : ℂ => c3 * z ^ 3) 0 := by fun_prop
  have h4 : ContDiffAt ℂ n (fun z : ℂ => c4 * z ^ 4) 0 := by fun_prop
  have he : (fun z : ℂ => c0 + c1 * z + c2 * z ^ 2 + c3 * z ^ 3 + c4 * z ^ 4) =
      (fun z : ℂ => c0 * z ^ 0 + c1 * z ^ 1 + c2 * z ^ 2 + c3 * z ^ 3 + c4 * z ^ 4) := by
    simp only [pow_zero, mul_one, pow_one]
  rw [he, emCoeff_add n (((h0.add h1).add h2).add h3) h4,
    emCoeff_add n ((h0.add h1).add h2) h3, emCoeff_add n (h0.add h1) h2, emCoeff_add n h0 h1]
  simp only [emCoeff_monomial, emQuartic]

theorem emACoeff_eq (n : ℕ) : diskCoeff diskA n = emACoeff n := by
  unfold diskA emACoeff
  exact diskCoeff_quartic _ _ _ _ _ n

theorem emJCoeff_eq (n : ℕ) : diskCoeff diskJ n = emJCoeff n := by
  unfold diskJ emJCoeff
  exact diskCoeff_quartic _ _ _ _ _ n

end BKQ
end
