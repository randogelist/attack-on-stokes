import FrontierArchive.FiniteChecker.QM28Main
import FrontierArchive.Reduced.ResidualDyadic

set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

namespace CollatzReducedFrontier

/-- The exact 22-class rooted residue carrier modulo 384 from the earlier
    rooted-certificate branch.  This file kernelizes the arithmetic carrier;
    the old rooted package supplies the integration theorem placing the
    globally least bad integer in this carrier. -/
def Rooted384 (n : Nat) : Prop :=
  n % 384 = 27 ∨ n % 384 = 31 ∨ n % 384 = 39 ∨
  n % 384 = 63 ∨ n % 384 = 91 ∨ n % 384 = 103 ∨
  n % 384 = 111 ∨ n % 384 = 123 ∨ n % 384 = 127 ∨
  n % 384 = 159 ∨ n % 384 = 175 ∨ n % 384 = 199 ∨
  n % 384 = 219 ∨ n % 384 = 231 ∨ n % 384 = 255 ∨
  n % 384 = 283 ∨ n % 384 = 295 ∨ n % 384 = 303 ∨
  n % 384 = 319 ∨ n % 384 = 327 ∨ n % 384 = 367 ∨
  n % 384 = 379

instance instDecidableRooted384 : DecidablePred Rooted384 := fun n => by
  unfold Rooted384
  infer_instance

/-- The reduced arithmetic carrier: rooted mod 384, with every class already
    killed by the proved mod-256 strict-descent certificates removed. -/
def Reduced34 (n : Nat) : Prop :=
  Rooted384 n ∧ ¬ CollatzResidualDyadic.Closed256 n

instance instDecidableReduced34 : DecidablePred Reduced34 := fun n => by
  unfold Reduced34
  infer_instance

/-- Explicit search form of the reduced carrier, modulo lcm(384,256)=768. -/
def Reduced34Explicit (n : Nat) : Prop :=
  n % 768 = 27 ∨ n % 768 = 31 ∨ n % 768 = 63 ∨
  n % 768 = 91 ∨ n % 768 = 103 ∨ n % 768 = 111 ∨
  n % 768 = 127 ∨ n % 768 = 159 ∨ n % 768 = 231 ∨
  n % 768 = 255 ∨ n % 768 = 283 ∨ n % 768 = 303 ∨
  n % 768 = 319 ∨ n % 768 = 327 ∨ n % 768 = 367 ∨
  n % 768 = 411 ∨ n % 768 = 415 ∨ n % 768 = 423 ∨
  n % 768 = 447 ∨ n % 768 = 487 ∨ n % 768 = 495 ∨
  n % 768 = 507 ∨ n % 768 = 511 ∨ n % 768 = 543 ∨
  n % 768 = 559 ∨ n % 768 = 583 ∨ n % 768 = 603 ∨
  n % 768 = 615 ∨ n % 768 = 639 ∨ n % 768 = 667 ∨
  n % 768 = 679 ∨ n % 768 = 703 ∨ n % 768 = 751 ∨
  n % 768 = 763

instance instDecidableReduced34Explicit : DecidablePred Reduced34Explicit := fun n => by
  unfold Reduced34Explicit
  infer_instance

/-- Kernel count of the old rooted carrier. -/
theorem rooted384_card :
    ((Finset.range 384).filter Rooted384).card = 22 := by
  decide

/-- Kernel count of the new top-level search carrier. -/
theorem reduced34_card :
    ((Finset.range 768).filter Reduced34).card = 34 := by
  decide

/-- The semantic definition `Rooted384 AND NOT Closed256` is exactly the
    displayed 34-residue table on one complete period. -/
theorem reduced34_explicit_period :
    ∀ r : Fin 768, Reduced34 r.1 ↔ Reduced34Explicit r.1 := by
  decide

/-- The explicit displayed table itself has exactly 34 residues. -/
theorem reduced34_explicit_card :
    ((Finset.range 768).filter Reduced34Explicit).card = 34 := by
  decide

/-- The globally least positive nonterminating integer.  This is intentionally
    stronger than `NativeBadMinimum`: the rooted-384 branch constrains this
    global least bad integer, not every orbit-component minimum. -/
def GlobalBadMinimum (m : Nat) : Prop :=
  0 < m ∧ ¬ CollatzDaggerActual.ReachesOne m ∧
    ∀ y, 0 < y → ¬ CollatzDaggerActual.ReachesOne y → m ≤ y

/-- Failure of Collatz produces a global least bad integer. -/
theorem not_collatz_has_global_bad_minimum
    (h : ¬ CollatzDaggerActual.Collatz) :
    ∃ m, GlobalBadMinimum m := by
  classical
  have hex : ∃ n, 0 < n ∧ ¬ CollatzDaggerActual.ReachesOne n := by
    apply Classical.byContradiction
    intro hnone
    apply h
    intro n hn
    apply Classical.byContradiction
    intro hbad
    exact hnone ⟨n, hn, hbad⟩
  obtain ⟨m, hm, hmin⟩ := CollatzDaggerActual.exists_least hex
  exact ⟨m, hm.1, hm.2, fun y hy hybad => hmin y ⟨hy, hybad⟩⟩

/-- A global least bad integer is, in particular, a minimum of its actual
    orbit-coalescence component. -/
theorem global_bad_minimum_is_native {m : Nat}
    (hm : GlobalBadMinimum m) : CollatzDaggerActual.NativeBadMinimum m := by
  refine ⟨hm.1, hm.2.1, ?_⟩
  intro y hy hmerge
  have hybad : ¬ CollatzDaggerActual.ReachesOne y := by
    intro hygood
    exact hm.2.1 (CollatzDaggerActual.merge_reachesOne hmerge hygood)
  exact hm.2.2 y hy hybad

/-- The ordinary Collatz maps in the QM28 and dyadic-descent files are
    definitionally the same. -/
theorem ordinary_maps_agree (n : Nat) :
    CollatzResidualDyadic.C n = CollatzDaggerActual.C n := by
  rfl

theorem ordinary_iterates_agree (k n : Nat) :
    CollatzResidualDyadic.iter k n = CollatzDaggerActual.iter k n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
      change CollatzResidualDyadic.iter k (CollatzResidualDyadic.C n) =
        CollatzDaggerActual.iter k (CollatzDaggerActual.C n)
      calc
        _ = CollatzDaggerActual.iter k (CollatzResidualDyadic.C n) :=
          ih (CollatzResidualDyadic.C n)
        _ = CollatzDaggerActual.iter k (CollatzDaggerActual.C n) :=
          congrArg (CollatzDaggerActual.iter k) (ordinary_maps_agree n)

/-- A strict forward descent is incompatible with an actual component minimum. -/
theorem descent_excludes_native_bad_minimum {m : Nat}
    (hd : CollatzResidualDyadic.HasDescent m) :
    ¬ CollatzDaggerActual.NativeBadMinimum m := by
  intro hm
  obtain ⟨k, hk⟩ := hd
  have hk' : CollatzDaggerActual.iter k m < m := by
    rw [← ordinary_iterates_agree k m]
    exact hk
  have hypos : 0 < CollatzDaggerActual.iter k m := by
    have hreachpos : ∀ j n, 0 < n → 0 < CollatzDaggerActual.iter j n := by
      intro j
      induction j with
      | zero =>
          intro n hn
          exact hn
      | succ j ih =>
          intro n hn
          apply ih
          unfold CollatzDaggerActual.C
          split <;> omega
    exact hreachpos k m hm.1
  have hmerge : CollatzDaggerActual.Merge m (CollatzDaggerActual.iter k m) := by
    exact ⟨k, 0, rfl⟩
  have hle := hm.2.2 (CollatzDaggerActual.iter k m) hypos hmerge
  omega

/-- Every number in one of the seven mod-256 closed classes has an actual
    strict forward descent, using the already kernelized certificates. -/
theorem closed256_hasDescent {n : Nat}
    (h : CollatzResidualDyadic.Closed256 n) :
    CollatzResidualDyadic.HasDescent n := by
  unfold CollatzResidualDyadic.Closed256 at h
  rcases h with h | h | h | h | h | h | h
  · have hdiv : n % 256 + 256 * (n / 256) = n := Nat.mod_add_div n 256
    have hn : n = 256 * (n / 256) + 39 := by omega
    rw [hn]
    exact CollatzResidualDyadic.closed256_progression_hasDescent 39 (n / 256)
      (Or.inl rfl)
  · have hdiv : n % 256 + 256 * (n / 256) = n := Nat.mod_add_div n 256
    have hn : n = 256 * (n / 256) + 79 := by omega
    rw [hn]
    exact CollatzResidualDyadic.closed256_progression_hasDescent 79 (n / 256)
      (Or.inr (Or.inl rfl))
  · have hdiv : n % 256 + 256 * (n / 256) = n := Nat.mod_add_div n 256
    have hn : n = 256 * (n / 256) + 95 := by omega
    rw [hn]
    exact CollatzResidualDyadic.closed256_progression_hasDescent 95 (n / 256)
      (Or.inr (Or.inr (Or.inl rfl)))
  · have hdiv : n % 256 + 256 * (n / 256) = n := Nat.mod_add_div n 256
    have hn : n = 256 * (n / 256) + 123 := by omega
    rw [hn]
    exact CollatzResidualDyadic.closed256_progression_hasDescent 123 (n / 256)
      (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · have hdiv : n % 256 + 256 * (n / 256) = n := Nat.mod_add_div n 256
    have hn : n = 256 * (n / 256) + 175 := by omega
    rw [hn]
    exact CollatzResidualDyadic.closed256_progression_hasDescent 175 (n / 256)
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  · have hdiv : n % 256 + 256 * (n / 256) = n := Nat.mod_add_div n 256
    have hn : n = 256 * (n / 256) + 199 := by omega
    rw [hn]
    exact CollatzResidualDyadic.closed256_progression_hasDescent 199 (n / 256)
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  · have hdiv : n % 256 + 256 * (n / 256) = n := Nat.mod_add_div n 256
    have hn : n = 256 * (n / 256) + 219 := by omega
    rw [hn]
    exact CollatzResidualDyadic.closed256_progression_hasDescent 219 (n / 256)
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))

/-- Therefore a native bad minimum, and hence a global bad minimum, cannot
    occupy any of the seven closed mod-256 classes. -/
theorem native_bad_minimum_not_closed256 {m : Nat}
    (hm : CollatzDaggerActual.NativeBadMinimum m) :
    ¬ CollatzResidualDyadic.Closed256 m := by
  intro hclosed
  exact (descent_excludes_native_bad_minimum (closed256_hasDescent hclosed)) hm

theorem global_bad_minimum_not_closed256 {m : Nat}
    (hm : GlobalBadMinimum m) :
    ¬ CollatzResidualDyadic.Closed256 m :=
  native_bad_minimum_not_closed256 (global_bad_minimum_is_native hm)

/-- Integration interface for the already-proved exact rooted-384 branch.
    It deliberately talks only about the globally least bad integer, which is
    exactly what the old rooted representative theorem justifies. -/
structure Rooted384Anchor where
  global_bad_minimum_rooted384 :
    ∀ m, GlobalBadMinimum m → Rooted384 m

/-- Rooted-384 plus the proved mod-256 strict descent leaves exactly Reduced34. -/
theorem global_bad_minimum_reduced34
    (A : Rooted384Anchor) {m : Nat} (hm : GlobalBadMinimum m) :
    Reduced34 m := by
  exact ⟨A.global_bad_minimum_rooted384 m hm,
    global_bad_minimum_not_closed256 hm⟩

/-- The actual QM28 witness predicate at one integer. -/
def QM28At (m : Nat) : Prop :=
  ∃ t, CollatzDaggerActual.Merge m (CollatzDaggerActual.S t) ∧ 28 * t ≤ m

/-- Search target: QM28 is needed only for a hypothetical globally least bad
    integer, and that integer is already constrained to Reduced34. -/
def ReducedLeastQM28 : Prop :=
  ∀ m, GlobalBadMinimum m → Reduced34 m → QM28At m

/-- Collatz makes the reduced least-bad obligation vacuous. -/
theorem collatz_implies_reducedLeastQM28
    (hC : CollatzDaggerActual.Collatz) : ReducedLeastQM28 := by
  intro m hm _
  exact False.elim (hm.2.1 (hC m hm.1))

/-- The reduced least-bad QM28 target is sufficient for full Collatz.
    The proof is the same exact 28t versus 27t+20 squeeze as RootQM28,
    but only at the global least bad integer. -/
theorem reducedLeastQM28_implies_collatz
    (A : Rooted384Anchor) (hQ : ReducedLeastQM28) :
    CollatzDaggerActual.Collatz := by
  classical
  apply Classical.byContradiction
  intro hbad
  obtain ⟨m, hm⟩ := not_collatz_has_global_bad_minimum hbad
  have hred : Reduced34 m := global_bad_minimum_reduced34 A hm
  obtain ⟨t, hmerge, hsize⟩ := hQ m hm hred
  have hmNative := global_bad_minimum_is_native hm
  have hendpoint : CollatzDaggerActual.Merge m (27 * t + 20) := by
    rw [← CollatzDaggerActual.block_holds t]
    exact CollatzDaggerActual.merge_iter_right hmerge 8
  have hpositive : 0 < 27 * t + 20 := by omega
  have hupper : m ≤ 27 * t + 20 :=
    hmNative.2.2 _ hpositive hendpoint
  have ht : t ≤ 20 :=
    CollatzDaggerActual.slope28_bound hsize hupper
  exact hm.2.1
    (CollatzDaggerActual.merge_reachesOne hmerge
      (CollatzDaggerActual.prefix_holds t ht))

/-- Main reduced equivalence.  Relative only to the already-proved rooted-384
    integration anchor, Collatz is equivalent to a QM28 obligation on the
    34 top-level mod-768 families. -/
theorem ACTUAL_COLLATZ_IFF_REDUCED_LEAST_QM28
    (A : Rooted384Anchor) :
    CollatzDaggerActual.Collatz ↔ ReducedLeastQM28 := by
  exact ⟨collatz_implies_reducedLeastQM28,
    reducedLeastQM28_implies_collatz A⟩

/-- Algebraic bad-boundary form of the same reduction. -/
def ReducedGlobalBadBoundary : Prop :=
  ∃ m, GlobalBadMinimum m ∧ Reduced34 m

theorem ACTUAL_COLLATZ_IFF_NO_REDUCED_GLOBAL_BAD_BOUNDARY
    (A : Rooted384Anchor) :
    CollatzDaggerActual.Collatz ↔ ¬ ReducedGlobalBadBoundary := by
  constructor
  · intro hC hboundary
    obtain ⟨m, hm, _⟩ := hboundary
    exact hm.2.1 (hC m hm.1)
  · intro hnone
    by_contra hbad
    obtain ⟨m, hm⟩ := not_collatz_has_global_bad_minimum hbad
    exact hnone ⟨m, hm, global_bad_minimum_reduced34 A hm⟩

/-- Frontier A integration theorem.  Supply the already-kernelized theorem
      Collatz ↔ FrontierA
    from the Frontier-A package; no analytic detail is re-assumed here. -/
theorem FRONTIER_A_IFF_REDUCED_LEAST_QM28
    (A : Rooted384Anchor) (FrontierA : Prop)
    (hFrontier : CollatzDaggerActual.Collatz ↔ FrontierA) :
    FrontierA ↔ ReducedLeastQM28 := by
  exact hFrontier.symm.trans (ACTUAL_COLLATZ_IFF_REDUCED_LEAST_QM28 A)

/-- Frontier A is equivalently emptiness of the reduced arithmetic bad boundary. -/
theorem FRONTIER_A_IFF_NO_REDUCED_GLOBAL_BAD_BOUNDARY
    (A : Rooted384Anchor) (FrontierA : Prop)
    (hFrontier : CollatzDaggerActual.Collatz ↔ FrontierA) :
    FrontierA ↔ ¬ ReducedGlobalBadBoundary := by
  exact hFrontier.symm.trans
    (ACTUAL_COLLATZ_IFF_NO_REDUCED_GLOBAL_BAD_BOUNDARY A)

/-- For comparison with the previous merged package: the universal RootQM28
    target implies the reduced least-bad target without any rooted input. -/
theorem rootQM28_implies_reducedLeastQM28
    (hQ : CollatzDaggerActual.RootQM28) : ReducedLeastQM28 := by
  intro m hm _
  exact hQ m (global_bad_minimum_is_native hm)

/-- Under the rooted-384 integration anchor the two propositions are equivalent,
    although their quantified domains are intentionally different. -/
theorem ROOT_QM28_IFF_REDUCED_LEAST_QM28
    (A : Rooted384Anchor) :
    CollatzDaggerActual.RootQM28 ↔ ReducedLeastQM28 := by
  exact CollatzDaggerActual.ACTUAL_COLLATZ_IFF_ROOT_QM28.symm.trans
    (ACTUAL_COLLATZ_IFF_REDUCED_LEAST_QM28 A)

end CollatzReducedFrontier
