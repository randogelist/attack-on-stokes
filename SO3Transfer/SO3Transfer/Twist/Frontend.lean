import SO3Transfer.Spine.Catalogue

/-!
# Twisted weak transfer for compact SO(3)

Theorem corrected proves the positive statement for 4s² = 1.
Theorem pointwise supplies an exact witness at every prime.
Theorem zero_impossible recovers the original obstruction.
The definitions Statement, Classification and Finiteness specify the
converses studied in the separate proof modules.

The twist is part of the predicted parameter. The original eigenrelation,
the normalization of the Hecke sum and the class of systems are unchanged.
-/
namespace SO3Transfer.Twist

set_option autoImplicit false
noncomputable section
open scoped MatrixGroups

/-- At positive p this is exp(s log p). The value at zero is unused. -/
def unitAt (s : ℂ) (p : ℕ) : ℂˣ :=
  if h : p = 0 then 1
  else Units.mk0 ((p : ℂ) ^ s)
    (Complex.cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr h)))

theorem unitAt_val (s : ℂ) {p : ℕ} (hp : p.Prime) :
    (unitAt s p : ℂ) = (p : ℂ) ^ s := by
  rw [unitAt, dif_neg hp.ne_zero, Units.val_mk0]

/-- D_s(p) = diag(p^s,p^(-s)). -/
def target (s : ℂ) (p : ℕ) : SL(2, ℂ) := dualMap (unitAt s p)

theorem target_matrix (s : ℂ) {p : ℕ} (hp : p.Prime) :
    (target s p : Matrix (Fin 2) (Fin 2) ℂ) =
      !![(p : ℂ) ^ s, 0; 0, (p : ℂ) ^ (-s)] := by
  rw [target, dualMap_matrix, unitAt_val s hp, Complex.cpow_neg]

/-- Only the representative of the class may depend on the prime. -/
def MatchAt (P : CompactSystem) (s : ℂ) (p : ℕ) : Prop :=
  ∃ g : SL(2, ℂ), P.param p = g * target s p * g⁻¹

def Hits (P : CompactSystem) (s : ℂ) : Set ℕ :=
  {p | p.Prime ∧ MatchAt P s p}

/-- One fixed target system works outside a finite set of primes. -/
def Transfers (P : CompactSystem) (s : ℂ) : Prop :=
  ∃ S : Set ℕ, S.Finite ∧ ∀ p : ℕ, p.Prime → p ∉ S → MatchAt P s p

def Realizable (s : ℂ) : Prop := ∃ P : CompactSystem, Transfers P s

def Allowed (s : ℂ) : Prop := s = 1 / 2 ∨ s = -(1 / 2)

/-- The requested complex classification. This declaration is a proposition. -/
def Statement : Prop := ∀ s : ℂ, Realizable s ↔ Allowed s

/-- A stronger obstruction than failure of cofinite matching. -/
def Finiteness : Prop :=
  ∀ s : ℂ, ¬ Allowed s → ∀ P : CompactSystem, (Hits P s).Finite

/-- One fixed instance of the catalogue's data format. The source index s
is the exponent of the proposed twist. It ranges over all complex numbers. -/
def family : Catalogue.FunctorialityData ℚ where
  Place := Catalogue.PrimePlace
  AutomorphicH := ℂ
  AutomorphicG := CompactSystem
  DualH := ℂˣ
  DualG := SL(2, ℂ)
  lHom := fun z => dualMap z
  unramifiedH := fun _ _ => True
  unramifiedG := fun v P => v.val ∉ P.exc
  satakeH := fun v s => unitAt s v.val
  satakeG := fun v P => P.param v.val

def Exact (s : ℂ) : Prop := ∃ P : CompactSystem, Catalogue.IsTransfer family s P

/-- The positive correction, quantified over the entire input family. -/
def Corrected : Prop :=
  ∀ s : ℂ, 4 * s ^ 2 = 1 → ∃ P : CompactSystem, Catalogue.IsTransfer family s P

/-- The desired sharp converse has no analytic hypothesis in its statement. -/
def Classification : Prop :=
  ∀ s : ℂ, (∃ P : CompactSystem, Catalogue.IsTransfer family s P) ↔ 4 * s ^ 2 = 1

theorem allowed_iff_square (s : ℂ) : Allowed s ↔ 4 * s ^ 2 = 1 := by
  constructor
  · rintro (rfl | rfl) <;> norm_num
  · intro hs
    have hz : (s - 1 / 2) * (s - -(1 / 2)) = 0 := by
      linear_combination (1 / 4 : ℂ) * hs
    exact (mul_eq_zero.mp hz).imp sub_eq_zero.mp sub_eq_zero.mp

theorem target_zero (p : ℕ) : target 0 p = dualMap 1 := by
  unfold target
  apply congrArg dualMap
  apply Units.ext
  by_cases h : p = 0
  · rw [unitAt, dif_pos h]
  · rw [unitAt, dif_neg h, Units.val_mk0, Complex.cpow_zero, Units.val_one]

theorem transfers_zero (P : CompactSystem) :
    Transfers P 0 ↔ WeakTransfer P.param := by
  simp only [Transfers, WeakTransfer, MatchAt, target_zero, Matches]

theorem zero_impossible : ¬ Realizable 0 := by
  rintro ⟨P, hP⟩
  exact P.no_transfer ((transfers_zero P).mp hP)

theorem infinite_hits {P : CompactSystem} {s : ℂ} (h : Transfers P s) :
    (Hits P s).Infinite := by
  rintro hf
  obtain ⟨S, hS, hmatch⟩ := h
  apply Nat.infinite_setOfPred_prime
  apply (hS.union hf).subset
  intro p hp
  by_cases e : p ∈ S
  · exact Or.inl e
  · exact Or.inr ⟨hp, hmatch p hp e⟩

/-- Shift the exponent so the two summands multiply to p. -/
def weight (p : ℕ) (r : ℂ) : ℂ :=
  (p : ℂ) ^ r + (p : ℂ) ^ (1 - r)

theorem weight_product {p : ℕ} (hp : p.Prime) (r : ℂ) :
    (p : ℂ) ^ r * (p : ℂ) ^ (1 - r) = (p : ℂ) := by
  rw [← Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hp.ne_zero),
    show r + (1 - r) = 1 by ring, Complex.cpow_one]

theorem target_value {p : ℕ} (hp : p.Prime) (s : ℂ) :
    satakeValue p (target s p) = weight p (1 / 2 + s) := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have root : (Real.sqrt (p : ℝ) : ℂ) = (p : ℂ) ^ (1 / 2 : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (Nat.cast_nonneg p)]
    norm_num
  rw [satakeValue, target, trace_dualMap, unitAt_val s hp, root,
    mul_add, ← Complex.cpow_neg, ← Complex.cpow_add _ _ hp0,
    ← Complex.cpow_add _ _ hp0, weight,
    show (1 : ℂ) / 2 + -s = 1 - (1 / 2 + s) by ring]

theorem match_value {P : CompactSystem} {s : ℂ} {p : ℕ}
    (hp : p.Prime) (hm : MatchAt P s p) :
    satakeValue p (P.param p) = weight p (1 / 2 + s) := by
  obtain ⟨g, hg⟩ := hm
  rw [hg, satakeValue_conjugate, target_value hp]

end
end SO3Transfer.Twist

/-!
Two formulations of existence. The catalogue asks for equality, while
the geometric formulation only asks for conjugacy. The same candidate
need not satisfy both. Replacing its representatives preserves its
Hecke equation off a finite set because that equation uses the trace.
-/
namespace SO3Transfer.Twist
set_option autoImplicit false
noncomputable section
open scoped MatrixGroups

theorem exact_implies_realizable {s : ℂ} (h : Exact s) : Realizable s := by
  obtain ⟨P, S, hS, h⟩ := h
  let idx : family.Place → ℕ := fun v => (show Catalogue.PrimePlace from v).val
  refine ⟨P, idx '' S, hS.image idx, ?_⟩
  intro p hp hep
  let v : family.Place := (⟨p, hp⟩ : Catalogue.PrimePlace)
  have hv : v ∉ S := fun hs => hep ⟨v, hs, rfl⟩
  have he : target s p = P.param p := (h v hv trivial).2
  exact ⟨1, by simp only [one_mul, inv_one, mul_one, he]⟩

theorem realizable_implies_exact {s : ℂ} (h : Realizable s) : Exact s := by
  obtain ⟨P, S, hS, hm⟩ := h
  let E := P.exc ∪ S
  have hf : E.Finite := P.finite_exc.union hS
  have he : ∀ p : ℕ, p.Prime → p ∉ E → RightSum P.F p (satakeValue p (target s p)) := by
    intro p hp hep
    have hg : p ∉ P.exc := fun hmem => hep (Or.inl hmem)
    have hs : p ∉ S := fun hmem => hep (Or.inr hmem)
    rw [target_value hp, ← match_value hp (hm p hp hs)]
    exact P.eigen p hp hg
  let Q : CompactSystem :=
    { P with param := target s, exc := E, finite_exc := hf, eigen := he }
  let exceptional : Set Catalogue.PrimePlace := Subtype.val ⁻¹' E
  have hfin : exceptional.Finite := by
    change (Subtype.val ⁻¹' E : Set Catalogue.PrimePlace).Finite
    exact hf.preimage (fun _ _ _ _ h => Subtype.ext h)
  refine ⟨Q, exceptional, hfin, ?_⟩
  intro v hv _
  exact ⟨hv, rfl⟩

theorem exact_iff_realizable (s : ℂ) : Exact s ↔ Realizable s :=
  ⟨exact_implies_realizable, realizable_implies_exact⟩

theorem allowed_value {s : ℂ} (hs : Allowed s) {p : ℕ} (hp : p.Prime) :
    satakeValue p (target s p) = (p : ℂ) + 1 := by
  rw [target_value hp, weight]
  rcases hs with rfl | rfl
  · rw [show (1 : ℂ) / 2 + 1 / 2 = 1 by norm_num, sub_self,
      Complex.cpow_one, Complex.cpow_zero]
  · rw [add_neg_cancel, sub_zero, Complex.cpow_zero, Complex.cpow_one, add_comm]

/-- At each sign, retain the original constant eigenfunction, changing
only its parameter representative. Every prime is good. -/
def witness (s : ℂ) (hs : Allowed s) : CompactSystem :=
  { constantSystem with
    param := target s
    eigen := by
      intro p hp he
      rw [allowed_value hs hp, ← degreeParameter_value p hp.pos]
      exact constantSystem.eigen p hp he }

theorem witness_all (s : ℂ) (hs : Allowed s) :
    ∀ p : ℕ, p.Prime → (witness s hs).param p = target s p := by
  intro p _
  rfl

theorem witness_exact (s : ℂ) (hs : Allowed s) :
    Catalogue.IsTransfer family s (witness s hs) := by
  refine ⟨∅, Set.finite_empty, ?_⟩
  intro v _ _
  exact ⟨Set.notMem_empty _, rfl⟩

theorem allowed_realizable {s : ℂ} (hs : Allowed s) : Realizable s :=
  exact_implies_realizable ⟨witness s hs, witness_exact s hs⟩

theorem both_signs : Realizable (1 / 2) ∧ Realizable (-(1 / 2)) :=
  ⟨allowed_realizable (Or.inl rfl), allowed_realizable (Or.inr rfl)⟩

/-- A positive repair with no transcendence hypothesis. -/
theorem corrected (s : ℂ) (hs : 4 * s ^ 2 = 1) :
    ∃ P : CompactSystem, Catalogue.IsTransfer family s P := by
  have ha := (allowed_iff_square s).mpr hs
  exact ⟨witness s ha, witness_exact s ha⟩

theorem corrected_statement : Corrected := corrected

/-- A pointwise form that needs neither an exceptional set nor an analytic input. -/
theorem pointwise (s : ℂ) (hs : 4 * s ^ 2 = 1) :
    ∃ P : CompactSystem, P.exc = ∅ ∧ ∀ p : ℕ, p.Prime → P.param p = target s p := by
  have ha := (allowed_iff_square s).mpr hs
  exact ⟨witness s ha, rfl, witness_all s ha⟩

end
end SO3Transfer.Twist
