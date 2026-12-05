import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

/-! Source candidate only. No compiler or kernel audit has been run.
The shortcut iteration convention agrees with PoincareSecond in the supplied
Collatz packages. The two outstanding literature/arithmetic transfers are
explicit theorem premises, not global axioms. -/

set_option autoImplicit false
noncomputable section
open scoped BigOperators
namespace FrontierSuper

def shortcut (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

def ordinary (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else 3 * n + 1

def iter (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, n => n
  | k + 1, n => iter f k (f n)

def ReachesOne (n : ℕ) : Prop := ∃ k : ℕ, iter shortcut k n = 1

def Bad (n : ℕ) : Prop := ¬ ReachesOne n

def ShortcutCollatz : Prop := ∀ n : ℕ, 0 < n → ReachesOne n

def Collatz : Prop := ∀ n : ℕ, 0 < n → ∃ k : ℕ, iter ordinary k n = 1

theorem iter_add (f : ℕ → ℕ) (a b n : ℕ) :
    iter f (a + b) n = iter f b (iter f a n) := by
  induction a generalizing n with
  | zero => simp [iter]
  | succ a ih =>
    simpa only [Nat.succ_add, iter] using ih (f n)

theorem shortcut_step_simulated (n : ℕ) :
    ∃ k : ℕ, iter ordinary k n = shortcut n := by
  by_cases h : n % 2 = 0
  · exact ⟨1, by simp [iter, ordinary, shortcut, h]⟩
  · have h' : (3 * n + 1) % 2 = 0 := by omega
    exact ⟨2, by simp [iter, ordinary, shortcut, h, h']⟩

theorem shortcut_iter_simulated (k n : ℕ) :
    ∃ t : ℕ, iter ordinary t n = iter shortcut k n := by
  induction k generalizing n with
  | zero => exact ⟨0, rfl⟩
  | succ k ih =>
    obtain ⟨a, ha⟩ := shortcut_step_simulated n
    obtain ⟨b, hb⟩ := ih (shortcut n)
    refine ⟨a + b, ?_⟩
    rw [iter_add, ha]
    exact hb

theorem shortcut_implies_collatz (h : ShortcutCollatz) : Collatz := by
  intro n hn
  obtain ⟨k, hk⟩ := h n hn
  obtain ⟨t, ht⟩ := shortcut_iter_simulated k n
  exact ⟨t, ht.trans hk⟩

def OddPositive (a : ℕ) : Prop := 0 < a ∧ a % 2 = 1

def UnitOdd (a : ℕ) : Prop := OddPositive a ∧ a % 3 ≠ 0

/-! Exact frozen renewal data. Values outside positive odd inputs are junk. -/
def ell (a : ℕ) : ℕ := (a + 1).factorization 2

def oddCore (a : ℕ) : ℕ := (a + 1) / 2 ^ ell a

def v (a : ℕ) : ℕ := (3 ^ ell a * oddCore a - 1).factorization 2

def renewal (a : ℕ) : ℕ := (3 ^ ell a * oddCore a - 1) / 2 ^ v a

def score (a : ℕ) : ℤ := 3 * ((min (v a) 2 : ℕ) : ℤ) - 2 * (ell a : ℤ)

def prefixScore (a k : ℕ) : ℤ :=
  ∑ i ∈ Finset.range k, score (iter renewal i a)

def NegativePrefix (m a : ℕ) : Prop :=
  ∀ k : ℕ, 0 < k → k ≤ m → prefixScore a k < 0

def Saturated (m a : ℕ) : Prop :=
  ∃ j : ℕ, j ≤ m ∧ NegativePrefix m (iter renewal j a)

/-- The selected cylinder is the actual least witnessing renewal prefix. -/
noncomputable def witnessDepth (m a : ℕ) : ℕ := by
  classical
  exact if h : Saturated m a then Nat.find h else 0

noncomputable def cylinderModulus (m a : ℕ) : ℕ :=
  2 ^ (1 + ∑ i ∈ Finset.range (witnessDepth m a + m),
    (ell (iter renewal i a) + v (iter renewal i a)))

/-- Independent, inclusive source cutoff; no diagonal rate is assumed. -/
noncomputable def Representatives (X m : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (X + 1)).filter (fun a => OddPositive a ∧ Saturated m a)

noncomputable def weight (a : ℕ) : ℝ :=
  (a : ℝ) ^ (-(4 / 5 : ℝ))

theorem weight_nonneg (a : ℕ) : 0 ≤ weight a :=
  Real.rpow_nonneg (Nat.cast_nonneg a) _

noncomputable def mass (P : ℕ → Prop) (X : ℕ) : ℝ := by
  classical
  exact ∑ a ∈ Finset.range (X + 1), if UnitOdd a ∧ P a then weight a else 0

noncomputable def Q (P : ℕ → ℕ → Prop) (X m : ℕ) : ℝ := mass (P m) X

noncomputable def badMass (X : ℕ) : ℝ := mass Bad X

theorem mass_nonneg (P : ℕ → Prop) (X : ℕ) : 0 ≤ mass P X := by
  classical
  unfold mass
  apply Finset.sum_nonneg
  intro a _
  split_ifs <;> first | exact weight_nonneg a | exact le_rfl

theorem mass_mono_cutoff (P : ℕ → Prop) {X Y : ℕ} (h : X ≤ Y) :
    mass P X ≤ mass P Y := by
  classical
  unfold mass
  apply Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Nat.succ_le_succ h))
  intro a _ _
  split_ifs <;> first | exact weight_nonneg a | exact le_rfl

theorem mass_congr_on (P R : ℕ → Prop) (X : ℕ)
    (h : ∀ a : ℕ, a ≤ X → UnitOdd a → (P a ↔ R a)) :
    mass P X = mass R X := by
  classical
  unfold mass
  apply Finset.sum_congr rfl
  intro a ha
  have ha' : a ≤ X := by
    have := Finset.mem_range.mp ha
    omega
  by_cases hu : UnitOdd a
  · simp [hu, h a ha' hu]
  · simp [hu]

def Stabilizes (P : ℕ → ℕ → Prop) : Prop :=
  ∀ a : ℕ, OddPositive a → ∃ M : ℕ, ∀ m : ℕ, M ≤ m → (P m a ↔ Bad a)

/-- On-paper renewal lemmas, isolated as exact receiving interfaces. -/
def BadRenewalPrefixWitness : Prop :=
  ∀ a : ℕ, OddPositive a → Bad a →
    ∃ j : ℕ, ∀ k : ℕ, 0 < k → prefixScore (iter renewal j a) k < 0

def GoodRenewalPrefixCutoff : Prop :=
  ∀ a : ℕ, OddPositive a → ReachesOne a →
    ∃ M : ℕ, ∀ j : ℕ, ∃ k : ℕ,
      0 < k ∧ k ≤ M ∧ 0 ≤ prefixScore (iter renewal j a) k

theorem renewal_stabilizes (hb : BadRenewalPrefixWitness)
    (hg : GoodRenewalPrefixCutoff) : Stabilizes Saturated := by
  classical
  intro a ha
  by_cases h : ReachesOne a
  · obtain ⟨M, hM⟩ := hg a ha h
    refine ⟨M, ?_⟩
    intro m hm
    constructor
    · intro hs
      obtain ⟨j, _hj, hp⟩ := hs
      obtain ⟨k, hk, hkM, hnonneg⟩ := hM j
      exact False.elim ((not_lt_of_ge hnonneg) (hp k hk (hkM.trans hm)))
    · intro hbad
      exact False.elim (hbad h)
  · obtain ⟨j, hj⟩ := hb a ha h
    refine ⟨j, ?_⟩
    intro m hm
    constructor
    · intro _
      exact h
    · intro _
      exact ⟨j, hm, fun k hk _ => hj k hk⟩

/-- A monotone survival companion, not a replacement of the frozen sets. -/
def Survives (m a : ℕ) : Prop :=
  ∀ k : ℕ, k ≤ m → iter shortcut k a ≠ 1

theorem survival_stabilizes : Stabilizes Survives := by
  classical
  intro a _ha
  by_cases h : ReachesOne a
  · obtain ⟨k, hk⟩ := h
    refine ⟨k, ?_⟩
    intro m hm
    constructor
    · intro hs
      exact False.elim (hs k hm hk)
    · intro hbad
      exact False.elim (hbad ⟨k, hk⟩)
  · refine ⟨0, ?_⟩
    intro m _hm
    constructor
    · intro _
      exact h
    · intro hbad k _hk heq
      exact hbad ⟨k, heq⟩

/-- Uniformization is over a *fixed finite source window*, not a diagonal. -/
theorem finite_stabilizes {P : ℕ → ℕ → Prop} (h : Stabilizes P) (X : ℕ) :
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m → ∀ a : ℕ, a ≤ X → OddPositive a →
      (P m a ↔ Bad a) := by
  classical
  induction X with
  | zero =>
    refine ⟨0, ?_⟩
    intro m _ a ha hp
    exact False.elim (by have := hp.1; omega)
  | succ X ih =>
    obtain ⟨M, hM⟩ := ih
    by_cases hodd : OddPositive (X + 1)
    · obtain ⟨L, hL⟩ := h (X + 1) hodd
      refine ⟨max M L, ?_⟩
      intro m hm a ha hp
      by_cases he : a = X + 1
      · subst a
        exact hL m ((le_max_right M L).trans hm)
      · exact hM m ((le_max_left M L).trans hm) a (by omega) hp
    · refine ⟨M, ?_⟩
      intro m hm a ha hp
      have hlt : a ≤ X := by
        by_contra hn
        have he : a = X + 1 := by omega
        exact hodd (he ▸ hp)
      exact hM m hm a hlt hp

theorem fixed_window_mass_stabilizes {P : ℕ → ℕ → Prop}
    (h : Stabilizes P) (X : ℕ) :
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m → Q P X m = badMass X := by
  obtain ⟨M, hM⟩ := finite_stabilizes h X
  refine ⟨M, ?_⟩
  intro m hm
  exact mass_congr_on (P m) Bad X (fun a ha hu => hM m hm a ha hu.1)

/-- Published inverse-basin bound plus elementary weighted transfer.
NOT a new axiom: a named, explicit theorem premise. See proof obligation K-L
in B_TIER.md. It is not discharged by this source packet. -/
def InverseBasinAmplification : Prop :=
  ∀ a : ℕ, 0 < a → Bad a → ∀ B : ℝ, ∃ X : ℕ, B < badMass X

def CofinalMassBound (P : ℕ → ℕ → Prop) : Prop :=
  ∃ C : ℝ, ∀ N₀ : ℕ, ∃ X : ℕ, N₀ ≤ X ∧ ∃ m : ℕ, X ≤ m ∧ Q P X m ≤ C

theorem badMass_zero_of_collatz (h : ShortcutCollatz) (X : ℕ) : badMass X = 0 := by
  classical
  unfold badMass mass
  apply Finset.sum_eq_zero
  intro a _ha
  by_cases hu : UnitOdd a
  · have hnot : ¬ Bad a := fun hb => hb (h a hu.1.1)
    simp [hu, hnot]
  · simp [hu]

theorem cofinal_mass_of_collatz {P : ℕ → ℕ → Prop}
    (hP : Stabilizes P) (hc : ShortcutCollatz) : CofinalMassBound P := by
  refine ⟨0, ?_⟩
  intro N₀
  obtain ⟨M, hM⟩ := fixed_window_mass_stabilizes hP N₀
  refine ⟨N₀, le_rfl, max M N₀, le_max_right _ _, ?_⟩
  rw [hM _ (le_max_left _ _), badMass_zero_of_collatz hc] <;> exact le_rfl

theorem cofinal_mass_implies_shortcut_collatz {P : ℕ → ℕ → Prop}
    (hP : Stabilizes P) (hAmp : InverseBasinAmplification)
    (hC : CofinalMassBound P) : ShortcutCollatz := by
  classical
  obtain ⟨C, hC⟩ := hC
  intro a ha
  by_contra hb
  obtain ⟨B, hB⟩ := hAmp a ha hb C
  obtain ⟨M, hM⟩ := fixed_window_mass_stabilizes hP B
  obtain ⟨X, hX, m, hm, hbound⟩ := hC (max B M)
  have hBX : B ≤ X := (le_max_left B M).trans hX
  have hMm : M ≤ m := ((le_max_right B M).trans hX).trans hm
  have hcompare : Q P B m ≤ Q P X m := mass_mono_cutoff (P m) hBX
  rw [hM m hMm] at hcompare
  exact (not_lt_of_ge (hcompare.trans hbound)) hB

theorem cofinal_mass_iff_shortcut_collatz {P : ℕ → ℕ → Prop}
    (hP : Stabilizes P) (hAmp : InverseBasinAmplification) :
    CofinalMassBound P ↔ ShortcutCollatz :=
  ⟨cofinal_mass_implies_shortcut_collatz hP hAmp, cofinal_mass_of_collatz hP⟩

theorem SURVIVAL_COFINAL_IFF_COLLATZ_SHORTCUT
    (hAmp : InverseBasinAmplification) : CofinalMassBound Survives ↔ ShortcutCollatz :=
  cofinal_mass_iff_shortcut_collatz survival_stabilizes hAmp

end FrontierSuper
