import SCBConservation.Link.Spine.Compact
import SCBConservation.Spine.Native

/-!
Comparison with the rational trials. The trial datum and its stopping
time can vary across pairs. The candidate x must work throughout a row.
-/
set_option autoImplicit false
noncomputable section
namespace SCBConservation.Link
open MethbokeAddon.EhrenfestObstruction

namespace Family
variable {X : Type} (A : Family X)

/-- The comparison allows a drift error up to the unused slope margin.
At the trial time the candidate reaches at least the trial enstrophy. -/
def aligned (x : X) (B m n : ℕ) : Prop :=
  ∃ (p : SmoothDatum) (q : ℚ), Native.Trial B (m+1) n p q ∧
    canonicalEnstrophy 1 zero_lt_one p n (q : ℝ) ≤
      canonicalEnstrophy A.ν A.hν (A.datum x) n (q : ℝ) ∧
    ∀ t : ℝ, 0 ≤ t → t ≤ (q : ℝ) →
      canonicalDrift A.ν A.hν (A.datum x) A.r n t -
        canonicalDrift 1 zero_lt_one p 1 n t ≤ 1 / (B : ℝ) - A.δ

/-- A time with the entire path still below m+1 must precede the trial
time. This transfers the drift bound only on the part that is needed. -/
theorem floor_of_aligned {x : X} {B m n : ℕ} (cap : A.δ ≤ 1)
    (h : A.aligned x B m n) :
    A.δ ≤ SCBGoal02.floorAt A.ν A.hν (A.datum x) A.r m n := by
  obtain ⟨p, q, ⟨_, _, hq, _, he, hd⟩, hcross, herr⟩ := h
  have hc : (m : ℝ) + 1 < canonicalEnstrophy A.ν A.hν (A.datum x) n (q : ℝ) := by
    simpa only [Nat.cast_add, Nat.cast_one] using he.trans_le hcross
  unfold SCBGoal02.floorAt
  refine le_csInf ⟨1, Or.inl rfl⟩ ?_
  intro z hz
  rcases hz with h₁ | ⟨t, ht, h₁⟩
  · rw [h₁]
    exact cap
  rw [h₁]
  have hq₀ : 0 ≤ (q : ℝ) := (Rat.cast_pos.mpr hq).le
  have htq : t ≤ (q : ℝ) := le_of_not_gt fun hgt =>
    (not_lt_of_ge hc.le) (ht.2 _ hq₀ hgt.le)
  have hu := hd t ht.1 htq
  have hneg : canonicalDrift A.ν A.hν (A.datum x) A.r n t ≤ -A.δ := by
    calc
      _ ≤ 1 / (B : ℝ) - A.δ + canonicalDrift 1 zero_lt_one p 1 n t :=
        sub_le_iff_le_add.mp (herr t ht.1 htq)
      _ ≤ 1 / (B : ℝ) - A.δ + -(1 / (B : ℝ)) := add_le_add le_rfl hu.le
      _ = -A.δ := by rw [sub_eq_add_neg, add_right_comm, add_neg_cancel, zero_add]
  have hrate : A.δ ≤ -canonicalDrift A.ν A.hν (A.datum x) A.r n t := by
    simpa only [neg_neg] using neg_le_neg hneg
  exact hrate.trans (le_max_right _ _)

end Family

/-- A concrete sufficient criterion expressed with Native.Trial. Each
certificate covers all active levels and cutoffs through k. -/
def TrialSound (D : Test) (C : Scheme) : Prop :=
  ∀ b : ℕ, (C.family b).δ ≤ 1 ∧ ∀ j : ℕ, ∃ k : ℕ, j ≤ k ∧
    ∀ c : ℕ, Standard.verifies D b k c →
      ∃ x : C.X b, ∀ m : ℕ, m ≤ k → ∀ n : ℕ, (C.family b).onset m ≤ n → n ≤ k →
        (C.family b).aligned x (b+1) m n

theorem compact_of_trials {D : Test} {C : Scheme} (h : TrialSound D C) :
    CompactSound D C := by
  intro b j
  obtain ⟨cap, rows⟩ := h b
  obtain ⟨k, hj, hk⟩ := rows j
  refine ⟨k, hj, ?_⟩
  intro c hc
  obtain ⟨x, hx⟩ := hk c hc
  exact ⟨x, ((C.family b).mem_window x k).mpr fun m hm n hn hnk =>
    (C.family b).floor_of_aligned cap (hx m hm n hn hnk)⟩

/-- The legacy checker route needs only the forward implication on
cofinal rows, plus the separate physical restart implication. -/
def CofinalSound (D : Test) : Prop :=
  ∀ b : ℕ, ∃ B : ℕ, 0 < B ∧ ∀ j : ℕ, ∃ k : ℕ, j ≤ k ∧
    ∀ c : ℕ, Standard.verifies D b k c → Native.Pass B (k+1)

/-- With a uniform source of certificates, coherent rows also supply the
original pointwise trials. For level m, request a row large enough to
include that level and its first cutoff. -/
theorem bounded_of_trials {D : Test} {C : Scheme} (h : TrialSound D C)
    (u : Standard.Uniform D) : Native.Bounded := by
  obtain ⟨b, hb⟩ := u
  apply Native.cofinal_iff.mpr
  refine ⟨b+1, Nat.succ_pos b, ?_⟩
  intro j
  let n := (C.family b).onset j
  obtain ⟨k, hk, row⟩ := (h b).2 (max j n)
  have hj := (le_max_left j n).trans hk
  have hn := (le_max_right j n).trans hk
  obtain ⟨c, hc⟩ := hb k
  obtain ⟨x, hx⟩ := row c hc
  obtain ⟨p, q, ht, _⟩ := hx j hj n le_rfl hn
  exact ⟨j+1, Nat.le_succ j, n, p, q, ht⟩

theorem cofinal_of_exact {D : Test} (e : Native.ExactChecker D) : CofinalSound D :=
  fun b => ⟨b+1, Nat.succ_pos b, fun j =>
    ⟨j, le_rfl, fun c hc => (e b j).mp ⟨c, hc⟩⟩⟩

theorem bounded_of_uniform {D : Test} (s : CofinalSound D)
    (h : Standard.Uniform D) : Native.Bounded := by
  obtain ⟨b, hb⟩ := h
  obtain ⟨B, hp, sound⟩ := s b
  apply Native.cofinal_iff.mpr
  refine ⟨B, hp, ?_⟩
  intro j
  obtain ⟨k, hj, hk⟩ := sound j
  obtain ⟨c, hc⟩ := hb k
  exact ⟨k+1, hj.trans (Nat.le_succ k), hk c hc⟩

end SCBConservation.Link
end
