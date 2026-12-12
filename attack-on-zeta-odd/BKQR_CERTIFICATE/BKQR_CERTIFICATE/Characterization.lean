import BKQR_CERTIFICATE.Adaptive

/-! The cutoff must be arbitrarily large at each selected level. The order
of quantifiers is necessary for the argument from the iterated limits. -/

namespace BKQ.Certificate.Strip
open Filter
open scoped Topology

/-- An arithmetic statement with no reference to zeta or to a limit. -/
def CofinalChecks : Prop :=
  ∀ J : ℕ, ∃ j ≥ J, ∀ N : ℕ, ∃ X ≥ N, checkBoth j X = true

private theorem cofinal_of_eventually
    (h : ∀ᶠ j in atTop, ∀ᶠ X in atTop, Hit 1 j X ∧ Hit 2 j X) :
    CofinalChecks := by
  intro J
  obtain ⟨j, hj, hjoint⟩ := ((eventually_ge_atTop J).and h).exists
  refine ⟨j, hj, ?_⟩
  intro N
  obtain ⟨X, hX, hhit⟩ := ((eventually_ge_atTop N).and hjoint).exists
  exact ⟨X, hX, (checkBoth_iff j X).mpr hhit⟩

theorem cofinal_of_bkqrh (hp : PrimeLimitEvaluation) (ha : AperyAtThree)
    (hd : DiskBounds) (cx : CX_BKQRH) : CofinalChecks :=
  cofinal_of_eventually (simultaneous_hits hp ha hd cx)

private theorem eventually_miss (hc : PairLaw evaluatedRows) (k : ℕ)
    (hk : ¬ Irrational (oddValue k)) :
    ∀ᶠ j in atTop, ∀ᶠ X in atTop, ¬ Hit k j X := by
  obtain ⟨row, hx, hj⟩ := hc.2 k 1
  have hm : 9 / 16 < evaluatedRows k 1 := by norm_num [evaluatedRows, hk]
  filter_upwards [hj.eventually (lt_mem_nhds hm)] with j h
  have h' : (9 / 16 : ℝ) < row j := h
  filter_upwards [(hx j).eventually (lt_mem_nhds h')] with X hx'
  intro hhit
  exact (not_lt.mpr (le_of_lt hx')) hhit.2.2

private theorem row_irrational_of_checks (hc : PairLaw evaluatedRows) (h : CofinalChecks)
    (k : ℕ) (hk : ∀ j X, Hit 1 j X ∧ Hit 2 j X → Hit k j X) :
    Irrational (oddValue k) := by
  by_contra hr
  obtain ⟨J, hJ⟩ := eventually_atTop.1 (eventually_miss hc k hr)
  obtain ⟨j, hj, hcut⟩ := h J
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hJ j hj)
  obtain ⟨X, hX, hcheck⟩ := hcut N
  exact hN X hX (hk j X ((checkBoth_iff j X).mp hcheck))

/-- Once the prime-pair evaluation is supplied, the two-order arithmetic
criterion itself needs neither a disk estimate nor any zero conjecture. -/
theorem cofinal_checks_iff (hc : PairLaw evaluatedRows) :
    CofinalChecks ↔ Irrational (riemannZeta 5).re ∧ Irrational (riemannZeta 7).re := by
  have e5 : oddValue 1 = (riemannZeta 5).re := by
    rw [oddValue_eq_zeta]
    norm_num [oddOrder]
  have e7 : oddValue 2 = (riemannZeta 7).re := by
    rw [oddValue_eq_zeta]
    norm_num [oddOrder]
  rw [← e5, ← e7]
  constructor
  · intro h
    exact ⟨row_irrational_of_checks hc h 1 (fun _ _ hp => hp.1),
      row_irrational_of_checks hc h 2 (fun _ _ hp => hp.2)⟩
  · rintro ⟨h5, h7⟩
    apply cofinal_of_eventually
    filter_upwards [eventually_hit hc 1 h5, eventually_hit hc 2 h7] with j hj5 hj7
    exact hj5.and hj7

end BKQ.Certificate.Strip
