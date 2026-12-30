import FrontierArchive.Affine.Reduced3072

set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

namespace CollatzReducedFrontier

open CollatzDaggerActual

/-- A symbolic affine family `a*k+b`. -/
structure Lin where
  a : Nat
  b : Nat
  deriving DecidableEq, Repr

def Lin.eval (L : Lin) (k : Nat) : Nat := L.a * k + L.b

private theorem chart_C_even (n : Nat) : C (2 * n) = n := by
  simp [C, Nat.mul_comm]

private theorem chart_C_odd (n : Nat) :
    C (2 * n + 1) = 3 * (2 * n + 1) + 1 := by
  simp [C, Nat.add_mod, Nat.mul_mod]

private theorem chart_C_even_affine (a b k : Nat) :
    C ((2 * a) * k + 2 * b) = a * k + b := by
  have h : (2 * a) * k + 2 * b = 2 * (a * k + b) := by
    simp only [Nat.mul_add, Nat.mul_assoc]
  rw [h, chart_C_even]

private theorem chart_C_odd_affine (a b k : Nat) :
    C ((2 * a) * k + (2 * b + 1)) = (6 * a) * k + (6 * b + 4) := by
  have h : (2 * a) * k + (2 * b + 1) = 2 * (a * k + b) + 1 := by
    simp only [Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]
  rw [h, chart_C_odd]
  simp [Nat.mul_add, ← Nat.mul_assoc, Nat.add_assoc]

/-- One ordinary-Collatz step on an affine family is accepted only while the
    free coefficient is even, so parity is uniform over the whole cell. -/
def linStep (L : Lin) : Option Lin :=
  if L.a % 2 = 0 then
    if L.b % 2 = 0 then
      some ⟨L.a / 2, L.b / 2⟩
    else
      some ⟨3 * L.a, 3 * L.b + 1⟩
  else
    none

/-- Executable symbolic ordinary iteration. -/
def linIter : Nat → Lin → Option Lin
  | 0, L => some L
  | u + 1, L =>
      match linStep L with
      | none => none
      | some L' => linIter u L'

private theorem decide_true_iff (P : Prop) [inst : Decidable P] :
    decide P = true ↔ P := by
  cases inst with
  | isTrue hp =>
      constructor
      · intro _; exact hp
      · intro _; rfl
  | isFalse hp =>
      constructor
      · intro h; cases h
      · intro h; exact False.elim (hp h)

/-- Soundness of one symbolic affine step. -/
theorem linStep_sound {L L' : Lin} (h : linStep L = some L') (k : Nat) :
    C (L.eval k) = L'.eval k := by
  rcases L with ⟨a, b⟩
  by_cases ha : a % 2 = 0
  · by_cases hb : b % 2 = 0
    · let aa := a / 2
      let bb := b / 2
      have haDiv : a % 2 + 2 * (a / 2) = a := Nat.mod_add_div a 2
      have hbDiv : b % 2 + 2 * (b / 2) = b := Nat.mod_add_div b 2
      have haEq : a = 2 * aa := by dsimp [aa]; omega
      have hbEq : b = 2 * bb := by dsimp [bb]; omega
      have hL : L' = ⟨aa, bb⟩ := by
        simpa [linStep, ha, hb, aa, bb] using h.symm
      subst L'
      rw [haEq, hbEq]
      exact chart_C_even_affine aa bb k
    · let aa := a / 2
      let bb := b / 2
      have haDiv : a % 2 + 2 * (a / 2) = a := Nat.mod_add_div a 2
      have hbDiv : b % 2 + 2 * (b / 2) = b := Nat.mod_add_div b 2
      have hb1 : b % 2 = 1 := by omega
      have haEq : a = 2 * aa := by dsimp [aa]; omega
      have hbEq : b = 2 * bb + 1 := by dsimp [bb]; omega
      have hL : L' = ⟨6 * aa, 6 * bb + 4⟩ := by
        simpa [linStep, ha, hb, haEq, hbEq, aa, bb, Nat.mul_add, Nat.mul_comm,
          Nat.mul_left_comm, Nat.mul_assoc, Nat.add_assoc] using h.symm
      subst L'
      rw [haEq, hbEq]
      exact chart_C_odd_affine aa bb k
  · simp [linStep, ha] at h

/-- Every successful symbolic iterate is an exact affine identity for all
    values of the free parameter. -/
theorem linIter_sound :
    ∀ u L L', linIter u L = some L' →
      ∀ k, iter u (L.eval k) = L'.eval k := by
  intro u
  induction u with
  | zero =>
      intro L L' h k
      simp [linIter] at h
      subst L'
      rfl
  | succ u ih =>
      intro L L' h k
      cases hs : linStep L with
      | none =>
          simp [linIter, hs] at h
      | some L1 =>
          have ht : linIter u L1 = some L' := by
            simpa [linIter, hs] using h
          change iter u (C (L.eval k)) = L'.eval k
          rw [linStep_sound hs k]
          exact ih L1 L' ht k

/-- Finite leaf language.  A descent leaf excludes a global/component minimum.
    A QM28 leaf supplies a bounded progression collision. -/
inductive Action where
  | descent (sourceSteps : Nat)
  | qm28 (sourceSteps targetSteps a b : Nat)
  deriving Repr

/-- Executable local checker.  For a QM28 leaf `t=a*k+b`. -/
def actionCheck (M R : Nat) : Action → Bool
  | .descent u =>
      match linIter u ⟨M, R⟩ with
      | none => false
      | some L => decide (L.a ≤ M ∧ L.b < R)
  | .qm28 u v a b =>
      match linIter u ⟨M, R⟩, linIter v ⟨32 * a, 32 * b + 23⟩ with
      | some Ls, some Lt =>
          decide (Ls = Lt ∧ 28 * a ≤ M ∧ 28 * b ≤ R)
      | _, _ => false

/-- Semantic closure of a whole affine cell. -/
def CellClosed (M R : Nat) : Prop :=
  (∃ u, ∀ k, iter u (M * k + R) < M * k + R) ∨
  (∀ k, QM28At (M * k + R))

/-- Local checker soundness: finite coefficient arithmetic proves the whole
    infinite affine cell. -/
theorem actionCheck_sound {M R : Nat} {act : Action}
    (h : actionCheck M R act = true) : CellClosed M R := by
  cases act with
  | descent u =>
      cases hs : linIter u ⟨M, R⟩ with
      | none =>
          simp [actionCheck, hs] at h
      | some L =>
          have hi : L.a ≤ M ∧ L.b < R :=
            (decide_true_iff _).mp (by simpa [actionCheck, hs] using h)
          left
          refine ⟨u, ?_⟩
          intro k
          have heq := linIter_sound u ⟨M, R⟩ L hs k
          have hmul : L.a * k ≤ M * k := Nat.mul_le_mul_right k hi.1
          have hlt : L.a * k + L.b < M * k + R :=
            Nat.add_lt_add_of_le_of_lt hmul hi.2
          calc
            iter u (M * k + R) = L.a * k + L.b := by
              simpa [Lin.eval] using heq
            _ < M * k + R := hlt
  | qm28 u v a b =>
      cases hs : linIter u ⟨M, R⟩ with
      | none =>
          simp [actionCheck, hs] at h
      | some Ls =>
          cases ht : linIter v ⟨32 * a, 32 * b + 23⟩ with
          | none =>
              simp [actionCheck, hs, ht] at h
          | some Lt =>
              have hc : Ls = Lt ∧ 28 * a ≤ M ∧ 28 * b ≤ R :=
                (decide_true_iff _).mp (by simpa [actionCheck, hs, ht] using h)
              rcases hc with ⟨hEq, ha, hb⟩
              subst Lt
              right
              intro k
              refine ⟨a * k + b, ?_, ?_⟩
              · have hsource := linIter_sound u ⟨M, R⟩ Ls hs k
                have htarget := linIter_sound v ⟨32 * a, 32 * b + 23⟩ Ls ht k
                have hS : (⟨32 * a, 32 * b + 23⟩ : Lin).eval k = S (a * k + b) := by
                  simp [Lin.eval, S, Nat.mul_add, ← Nat.mul_assoc, Nat.add_assoc]
                rw [hS] at htarget
                exact ⟨u, v, hsource.trans htarget.symm⟩
              · calc
                  28 * (a * k + b) = (28 * a) * k + 28 * b := by
                    simp [Nat.mul_add, Nat.mul_assoc]
                  _ ≤ M * k + R :=
                    Nat.add_le_add (Nat.mul_le_mul_right k ha) hb

/-- Fully executable finite quantifier. -/
def allFin : {n : Nat} → (Fin n → Bool) → Bool
  | 0, _ => true
  | n + 1, f => f 0 && allFin (fun i : Fin n => f i.succ)

theorem allFin_true : ∀ {n : Nat} (f : Fin n → Bool),
    allFin f = true ↔ ∀ i, f i = true := by
  intro n
  induction n with
  | zero =>
      intro f
      constructor
      · intro _ i; exact Fin.elim0 i
      · intro _; rfl
  | succ n ih =>
      intro f
      change (f 0 && allFin (fun i : Fin n => f i.succ)) = true ↔ _
      rw [Bool.and_eq_true]
      constructor
      · intro h i
        exact Fin.cases h.1 (fun j => (ih _).mp h.2 j) i
      · intro h
        exact ⟨h 0, (ih _).mpr (fun j => h j.succ)⟩

/-- A fixed-depth finite chart.  `r` selects one of 768 top residues and `s`
    selects the next `d` binary digits of the quotient. -/
structure FixedChart (d : Nat) where
  action : Fin 768 → Fin (2 ^ d) → Action

def chartModulus (d : Nat) : Nat := 768 * 2 ^ d

/-- Executable whole-chart checker.  Only the 34 reduced top residues create
    obligations; every obligation is a finite `actionCheck`. -/
def chartCheck {d : Nat} (W : FixedChart d) : Bool :=
  allFin (fun r : Fin 768 =>
    if decide (Reduced34Explicit r.1) then
      allFin (fun s : Fin (2 ^ d) =>
        actionCheck (chartModulus d) (768 * s.1 + r.1) (W.action r s))
    else true)

/-- Extract one checked cell from the finite Boolean chart. -/
theorem chartCheck_cell_sound {d : Nat} (W : FixedChart d)
    (hW : chartCheck W = true)
    (r : Fin 768) (hr : Reduced34Explicit r.1) (s : Fin (2 ^ d)) :
    CellClosed (chartModulus d) (768 * s.1 + r.1) := by
  have hrAll := (allFin_true _).mp hW r
  have hdec : decide (Reduced34Explicit r.1) = true :=
    (decide_true_iff _).mpr hr
  have hsAll :
      allFin (fun s : Fin (2 ^ d) =>
        actionCheck (chartModulus d) (768 * s.1 + r.1) (W.action r s)) = true := by
    simpa [chartCheck, hdec] using hrAll
  have hs := (allFin_true _).mp hsAll s
  exact actionCheck_sound hs

/-- Period reduction needed to select the top mod-768 chart row. -/
theorem reduced34_mod_reduced {m : Nat} (h : Reduced34 m) :
    Reduced34 (m % 768) := by
  rcases h with ⟨hroot, hclosed⟩
  constructor
  · unfold Rooted384 at hroot ⊢
    omega
  · intro hc
    apply hclosed
    unfold CollatzResidualDyadic.Closed256 at hc ⊢
    omega

theorem reduced34_implies_explicit_mod {m : Nat} (h : Reduced34 m) :
    Reduced34Explicit (m % 768) := by
  have hr : Reduced34 (m % 768) := reduced34_mod_reduced h
  exact (reduced34_explicit_period
    ⟨m % 768, Nat.mod_lt m (by decide)⟩).mp hr

/-- Main finite-chart soundness theorem.  No completeness of the chart language
    is assumed: an accepted chart is sufficient for the reduced QM28 target. -/
theorem checkedChart_implies_reducedLeastQM28 {d : Nat}
    (W : FixedChart d) (hW : chartCheck W = true) :
    ReducedLeastQM28 := by
  intro m hm hred
  have hpow : 0 < 2 ^ d := by
    induction d with
    | zero => decide
    | succ d ih =>
        rw [Nat.pow_succ]
        omega
  let r : Fin 768 := ⟨m % 768, Nat.mod_lt m (by decide)⟩
  let s : Fin (2 ^ d) :=
    ⟨(m / 768) % (2 ^ d), Nat.mod_lt (m / 768) hpow⟩
  let j : Nat := (m / 768) / (2 ^ d)
  have hr : Reduced34Explicit r.1 := by
    dsimp [r]
    exact reduced34_implies_explicit_mod hred
  have hmdiv : m % 768 + 768 * (m / 768) = m := Nat.mod_add_div m 768
  have hkdiv :
      (m / 768) % (2 ^ d) + (2 ^ d) * ((m / 768) / (2 ^ d)) = m / 768 :=
    Nat.mod_add_div (m / 768) (2 ^ d)
  have hrepr :
      m = chartModulus d * j + (768 * s.1 + r.1) := by
    dsimp [chartModulus, j, s, r]
    calc
      m = m % 768 + 768 * (m / 768) := hmdiv.symm
      _ = m % 768 +
          768 * ((m / 768) % (2 ^ d) + (2 ^ d) * ((m / 768) / (2 ^ d))) := by
            rw [hkdiv]
      _ = (768 * 2 ^ d) * ((m / 768) / (2 ^ d)) +
          (768 * ((m / 768) % (2 ^ d)) + m % 768) := by
            simp [Nat.mul_add, Nat.mul_assoc, Nat.add_assoc, Nat.add_comm,
              Nat.add_left_comm]
  have hcell := chartCheck_cell_sound W hW r hr s
  rcases hcell with hdesc | hqm
  · obtain ⟨u, hu⟩ := hdesc
    have hlt : iter u m < m := by
      rw [hrepr]
      exact hu j
    have hd : CollatzResidualDyadic.HasDescent m := by
      refine ⟨u, ?_⟩
      rw [ordinary_iterates_agree u m]
      exact hlt
    exact False.elim
      ((descent_excludes_native_bad_minimum hd) (global_bad_minimum_is_native hm))
  · have hq := hqm j
    rw [← hrepr] at hq
    exact hq

/-- Existence of one accepted finite chart is a genuine finite sufficient
    certificate proposition. -/
def AcceptedAffineChart : Prop :=
  ∃ d : Nat, ∃ W : FixedChart d, chartCheck W = true

theorem FINITE_AFFINE_CHART_IMPLIES_REDUCED_LEAST_QM28
    (h : AcceptedAffineChart) : ReducedLeastQM28 := by
  rcases h with ⟨d, W, hW⟩
  exact checkedChart_implies_reducedLeastQM28 W hW

/-- Relative only to the previously proved rooted-384 integration theorem,
    one accepted finite affine chart closes actual Collatz. -/
theorem FINITE_AFFINE_CHART_IMPLIES_COLLATZ
    (A : Rooted384Anchor) (h : AcceptedAffineChart) :
    CollatzDaggerActual.Collatz := by
  exact reducedLeastQM28_implies_collatz A
    (FINITE_AFFINE_CHART_IMPLIES_REDUCED_LEAST_QM28 h)

/-- Frontier A receives the same finite certificate through the already-proved
    semantic equivalence adapter. -/
theorem FINITE_AFFINE_CHART_IMPLIES_FRONTIER_A
    (A : Rooted384Anchor) (FrontierA : Prop)
    (hFrontier : CollatzDaggerActual.Collatz ↔ FrontierA)
    (h : AcceptedAffineChart) : FrontierA := by
  exact hFrontier.mp (FINITE_AFFINE_CHART_IMPLIES_COLLATZ A h)

end CollatzReducedFrontier
