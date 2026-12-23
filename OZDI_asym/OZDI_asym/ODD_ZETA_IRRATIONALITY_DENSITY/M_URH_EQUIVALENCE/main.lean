import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX03Cover
import Mathlib

/-! Conditional finite certificate receiver. No actual provider, calibration,
coverage, certificate soundness or existence is asserted. -/
namespace MURHEquivalence
abbrev Provider := ℕ → ℕ → ℤ
def denominator (L m : ℕ) : ℕ := 2 ^ (Nat.clog 2 m + L)
def signedPrefix (h : Provider) (L j r : ℕ) : ℚ :=
  -(∑ m ∈ Finset.Icc 2 r, (h j m : ℚ) / (denominator L m : ℚ)) / 200
def digit (h : Provider) (L j r : ℕ) : ℤ := ⌊signedPrefix h L j r⌋
def cubicSum (h : Provider) (L j k : ℕ) : ℤ :=
  ∑ r ∈ Finset.range (k^2), digit h L j r
def Pass (h : Provider) (L j k : ℕ) : Prop :=
  cubicSum h L j k ≤ (k : ℤ)^3
def AllPass (h : Provider) (L : ℕ) : Prop :=
  ∀ j k : ℕ, 1 ≤ j → 2 ≤ k → Pass h L j k
def stage (j k : ℕ) : ℕ := 2^(j-1) * (2*k-3)
def RejectAt (h : Provider) (L N : ℕ) : Prop :=
  ∃ j k : ℕ, 1 ≤ j ∧ 2 ≤ k ∧ stage j k = N ∧ ¬ Pass h L j k
def SpecNonhalt (h : Provider) (L : ℕ) : Prop :=
  ∀ N : ℕ, ¬ RejectAt h L N
theorem spec_nonhalt_iff (h : Provider) (L : ℕ) :
    SpecNonhalt h L ↔ AllPass h L := by
  classical
  constructor
  · intro hn j k hj hk
    by_contra hp
    exact hn (stage j k) ⟨j,k,hj,hk,rfl,hp⟩
  · intro ha N hr
    obtain ⟨j,k,hj,hk,_,hp⟩ := hr
    exact hp (ha j k hj hk)
def RowCalibration (h : Provider) (L : ℕ) (line : ℕ → Prop) : Prop :=
  ∀ j : ℕ, 1 ≤ j → ((∀ k : ℕ, 2 ≤ k → Pass h L j k) ↔ line j)
theorem all_pass_iff_rows {h : Provider} {L : ℕ} {line : ℕ → Prop}
    (hc : RowCalibration h L line) :
    AllPass h L ↔ (∀ j : ℕ, 1 ≤ j → line j) := by
  constructor
  · intro hp j hj
    exact (hc j hj).mp (fun k hk => hp j k hj hk)
  · intro hl j k hj hk
    exact (hc j hj).mpr (hl j hj) k hk
structure Coverage (line : ℕ → Prop) (U : Prop) : Prop where
  forward : (¬ U) → ∃ j : ℕ, 1 ≤ j ∧ ¬ line j
  reverse : (∃ j : ℕ, 1 ≤ j ∧ ¬ line j) → ¬ U
theorem rows_iff_target {line : ℕ → Prop} {U : Prop}
    (c : Coverage line U) : (∀ j : ℕ, 1 ≤ j → line j) ↔ U := by
  classical
  constructor
  · intro hl
    by_contra hu
    obtain ⟨j,hj,hn⟩ := c.forward hu
    exact hn (hl j hj)
  · intro hu j hj
    by_contra hn
    exact c.reverse ⟨j,hj,hn⟩ hu
theorem spec_nonhalt_iff_target {h : Provider} {L : ℕ} {line : ℕ → Prop}
    {U : Prop} (hc : RowCalibration h L line) (cov : Coverage line U) :
    SpecNonhalt h L ↔ U :=
  (spec_nonhalt_iff h L).trans ((all_pass_iff_rows hc).trans (rows_iff_target cov))
def FiniteWitness (h : Provider) (L : ℕ) : Prop :=
  ∃ j k : ℕ, 1 ≤ j ∧ 2 ≤ k ∧ ¬ Pass h L j k
theorem finiteWitness_iff_not_nonhalt (h : Provider) (L : ℕ) :
    FiniteWitness h L ↔ ¬ SpecNonhalt h L := by
  classical
  rw [spec_nonhalt_iff]
  unfold FiniteWitness AllPass
  push Not
  tauto
theorem target_of_finite_certificate {h : Provider} {L : ℕ} {U : Prop}
    (equiv : SpecNonhalt h L ↔ U) (check : ℕ → Bool)
    (sound : ∀ c, check c = true → SpecNonhalt h L)
    (existsCert : ∃ c, check c = true) : U := by
  obtain ⟨c,hc⟩ := existsCert
  exact equiv.mp (sound c hc)
#print axioms spec_nonhalt_iff_target
#print axioms target_of_finite_certificate
end MURHEquivalence
