import FrozenOrbitReduction
import Mathlib.Data.Nat.Find

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

namespace ConditionalClosure

open CollatzAP

abbrev Bad := CollatzDensity.Bad

/-- This family tests strict descent, not finite-time termination. -/
def D (j n : ℕ) : Prop :=
  FrozenC n ∧ ∀ i : ℕ, i ≤ 8 * j → n ≤ orbit i n

def DInf (n : ℕ) : Prop := ∀ j : ℕ, D j n

def Saturation (p : ℕ → Prop) (n : ℕ) : Prop :=
  0 < n ∧ ∃ c : ℕ, p c ∧ Meets n c

theorem d_zero (n : ℕ) : D 0 n ↔ FrozenC n := by
  simp [D]

theorem d_antitone {j k n : ℕ} (hjk : j ≤ k) (hn : D k n) : D j n := by
  exact ⟨hn.1, fun i hi => hn.2 i (by omega)⟩

theorem dinf_iff_never_descends (n : ℕ) :
    DInf n ↔ FrozenC n ∧ ∀ i : ℕ, n ≤ orbit i n := by
  constructor
  · intro h
    exact ⟨(h 0).1, fun i => (h i).2 i (by omega)⟩
  · rintro ⟨hc, h⟩ j
    exact ⟨hc, fun i _ => h i⟩

theorem dinf_bad {n : ℕ} (hn : DInf n) : Bad n := by
  obtain ⟨hc, hd⟩ := (dinf_iff_never_descends n).mp hn
  refine ⟨hc.1, ?_⟩
  rintro ⟨k, hk⟩
  have hlarge := frozen_gt_one hc
  have hsmall := hd k
  rw [hk] at hsmall
  omega

theorem saturation_subset_bad {n : ℕ} (hn : Saturation DInf n) : Bad n := by
  obtain ⟨hp, c, hc, hm⟩ := hn
  exact ⟨hp, fun ht => (dinf_bad hc).2 (terminates_of_meets (meets_symm hm) ht)⟩

private theorem positive_class_nonempty (n : ℕ) (hn : 0 < n) :
    ∃ c : ℕ, 0 < c ∧ Meets n c := ⟨n, hn, meets_refl n⟩

/-- The true minimum of the positive orbit-meeting class; zero is a convention. -/
noncomputable def mu (n : ℕ) : ℕ := by
  classical
  exact if hn : 0 < n then Nat.find (positive_class_nonempty n hn) else 0

theorem mu_zero : mu 0 = 0 := by simp [mu]

theorem mu_spec {n : ℕ} (hn : 0 < n) : 0 < mu n ∧ Meets n (mu n) := by
  classical
  simpa [mu, hn] using Nat.find_spec (positive_class_nonempty n hn)

theorem mu_minimal {n c : ℕ} (hn : 0 < n) (hc : 0 < c) (hm : Meets n c) :
    mu n ≤ c := by
  classical
  simpa [mu, hn] using Nat.find_min' (positive_class_nonempty n hn) ⟨hc, hm⟩

theorem mu_le_self {n : ℕ} (hn : 0 < n) : mu n ≤ n :=
  mu_minimal hn hn (meets_refl n)

theorem mu_le_orbit {n : ℕ} (hn : 0 < n) (k : ℕ) : mu n ≤ orbit k n :=
  mu_minimal hn (CollatzDensity.orbit_positive k n hn) (meets_orbit k n)

theorem terminates_iff_mu_one {n : ℕ} (hn : 0 < n) :
    Terminates n ↔ mu n = 1 := by
  constructor
  · intro ht
    have hlo := (mu_spec hn).1
    have hhi := mu_minimal hn (by decide : 0 < 1)
      ((terminates_iff_meets_one n).mp ht)
    omega
  · intro hm
    have hmeet := (mu_spec hn).2
    rw [hm] at hmeet
    exact (terminates_iff_meets_one n).mpr hmeet

theorem mu_never_descends {n : ℕ} (hn : 0 < n) (i : ℕ) :
    mu n ≤ orbit i (mu n) :=
  mu_minimal hn (CollatzDensity.orbit_positive i _ (mu_spec hn).1)
    (meets_trans (mu_spec hn).2 (meets_orbit i _))

theorem mu_one_or_frozen {n : ℕ} (hn : 0 < n) :
    mu n = 1 ∨ FrozenC (mu n) := by
  obtain ⟨c, hc, hle, hclass, hm⟩ := frozen_orbit_reduction (mu n) (mu_spec hn).1
  have hge := mu_minimal hn hc (meets_trans (mu_spec hn).2 hm)
  have heq : c = mu n := Nat.le_antisymm hle hge
  simpa only [heq] using hclass

theorem bad_iff_mu_in_dinf (n : ℕ) :
    Bad n ↔ DInf (mu n) := by
  by_cases hn : 0 < n
  · constructor
    · intro hb
      have hc : FrozenC (mu n) := by
        rcases mu_one_or_frozen hn with h1 | hc
        · exact (hb.2 ((terminates_iff_mu_one hn).mpr h1)).elim
        · exact hc
      exact (dinf_iff_never_descends _).mpr ⟨hc, mu_never_descends hn⟩
    · intro hd
      exact ⟨hn, fun ht => (dinf_bad hd).2
        (terminates_of_meets (meets_symm (mu_spec hn).2) ht)⟩
  · have hz : n = 0 := by omega
    subst n
    constructor
    · intro hb; exact (Nat.lt_irrefl 0 hb.1).elim
    · intro hd
      have hp := (dinf_bad hd).1
      rw [mu_zero] at hp
      omega

theorem bad_iff_saturation (n : ℕ) :
    Bad n ↔ Saturation DInf n := by
  constructor
  · intro hb
    exact ⟨hb.1, mu n, (bad_iff_mu_in_dinf n).mp hb, (mu_spec hb.1).2⟩
  · exact saturation_subset_bad

theorem saturation_eq_bad :
    Saturation DInf = Bad := by
  funext n
  exact propext (bad_iff_saturation n).symm

theorem least_bad_survives {n : ℕ}
    (hb : Bad n) (hmin : ∀ m : ℕ, Bad m → n ≤ m) : DInf n := by
  have hm : Bad (mu n) := CollatzDensity.bad_invariant n _ (mu_spec hb.1).2 hb
  have heq : mu n = n := Nat.le_antisymm (mu_le_self hb.1) (hmin _ hm)
  simpa only [heq] using (bad_iff_mu_in_dinf n).mp hb

end ConditionalClosure
