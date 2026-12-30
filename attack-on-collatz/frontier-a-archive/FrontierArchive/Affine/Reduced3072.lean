import FrontierArchive.Reduced.ReducedFrontier

set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

namespace CollatzReducedFrontier

/-- Second exact pruning layer: the 34 mod-768 carrier with all already-proved
    mod-1024 strict-descent classes removed.  The joint period is 3072. -/
def Reduced116 (n : Nat) : Prop :=
  Reduced34 n ∧ ¬ CollatzResidualDyadic.Closed1024 n

instance instDecidableReduced116 : DecidablePred Reduced116 := fun n => by
  unfold Reduced116
  infer_instance

/-- Kernel count on one complete joint period. -/
theorem reduced116_card :
    ((Finset.range 3072).filter Reduced116).card = 116 := by
  decide

/-- The 116 survivors are exactly in the depth-ten heavy shortcut layer. -/
theorem reduced116_heavy10_period :
    ∀ r : Fin 3072, Reduced116 r.1 →
      7 ≤ CollatzResidualDyadic.oddCount 10 (r.1 % 1024) := by
  decide

/-- Every listed mod-1024 closed class gives an actual strict forward descent. -/
theorem closed1024_hasDescent {n : Nat}
    (h : CollatzResidualDyadic.Closed1024 n) :
    CollatzResidualDyadic.HasDescent n := by
  unfold CollatzResidualDyadic.Closed1024 at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h
  · have hdiv : n % 1024 + 1024 * (n / 1024) = n := Nat.mod_add_div n 1024
    have hn : n = 1024 * (n / 1024) + 287 := by omega
    rw [hn]
    exact CollatzResidualDyadic.closed1024_progression_hasDescent 287 (n / 1024)
      (Or.inl rfl)
  · have hdiv : n % 1024 + 1024 * (n / 1024) = n := Nat.mod_add_div n 1024
    have hn : n = 1024 * (n / 1024) + 347 := by omega
    rw [hn]
    exact CollatzResidualDyadic.closed1024_progression_hasDescent 347 (n / 1024)
      (Or.inr (Or.inl rfl))
  · have hdiv : n % 1024 + 1024 * (n / 1024) = n := Nat.mod_add_div n 1024
    have hn : n = 1024 * (n / 1024) + 367 := by omega
    rw [hn]
    exact CollatzResidualDyadic.closed1024_progression_hasDescent 367 (n / 1024)
      (Or.inr (Or.inr (Or.inl rfl)))
  · have hdiv : n % 1024 + 1024 * (n / 1024) = n := Nat.mod_add_div n 1024
    have hn : n = 1024 * (n / 1024) + 423 := by omega
    rw [hn]
    exact CollatzResidualDyadic.closed1024_progression_hasDescent 423 (n / 1024)
      (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · have hdiv : n % 1024 + 1024 * (n / 1024) = n := Nat.mod_add_div n 1024
    have hn : n = 1024 * (n / 1024) + 507 := by omega
    rw [hn]
    exact CollatzResidualDyadic.closed1024_progression_hasDescent 507 (n / 1024)
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  · have hdiv : n % 1024 + 1024 * (n / 1024) = n := Nat.mod_add_div n 1024
    have hn : n = 1024 * (n / 1024) + 575 := by omega
    rw [hn]
    exact CollatzResidualDyadic.closed1024_progression_hasDescent 575 (n / 1024)
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  · have hdiv : n % 1024 + 1024 * (n / 1024) = n := Nat.mod_add_div n 1024
    have hn : n = 1024 * (n / 1024) + 583 := by omega
    rw [hn]
    exact CollatzResidualDyadic.closed1024_progression_hasDescent 583 (n / 1024)
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
  · have hdiv : n % 1024 + 1024 * (n / 1024) = n := Nat.mod_add_div n 1024
    have hn : n = 1024 * (n / 1024) + 735 := by omega
    rw [hn]
    exact CollatzResidualDyadic.closed1024_progression_hasDescent 735 (n / 1024)
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
  · have hdiv : n % 1024 + 1024 * (n / 1024) = n := Nat.mod_add_div n 1024
    have hn : n = 1024 * (n / 1024) + 815 := by omega
    rw [hn]
    exact CollatzResidualDyadic.closed1024_progression_hasDescent 815 (n / 1024)
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
  · have hdiv : n % 1024 + 1024 * (n / 1024) = n := Nat.mod_add_div n 1024
    have hn : n = 1024 * (n / 1024) + 923 := by omega
    rw [hn]
    exact CollatzResidualDyadic.closed1024_progression_hasDescent 923 (n / 1024)
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
  · have hdiv : n % 1024 + 1024 * (n / 1024) = n := Nat.mod_add_div n 1024
    have hn : n = 1024 * (n / 1024) + 975 := by omega
    rw [hn]
    exact CollatzResidualDyadic.closed1024_progression_hasDescent 975 (n / 1024)
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
  · have hdiv : n % 1024 + 1024 * (n / 1024) = n := Nat.mod_add_div n 1024
    have hn : n = 1024 * (n / 1024) + 999 := by omega
    rw [hn]
    exact CollatzResidualDyadic.closed1024_progression_hasDescent 999 (n / 1024)
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))))))

/-- A global bad minimum cannot occupy a mod-1024 closed class. -/
theorem global_bad_minimum_not_closed1024 {m : Nat}
    (hm : GlobalBadMinimum m) :
    ¬ CollatzResidualDyadic.Closed1024 m := by
  intro hclosed
  exact (descent_excludes_native_bad_minimum (closed1024_hasDescent hclosed))
    (global_bad_minimum_is_native hm)

/-- Rooted-384 plus both kernelized dyadic pruning layers leaves the 116-class
    joint-period carrier modulo 3072. -/
theorem global_bad_minimum_reduced116
    (A : Rooted384Anchor) {m : Nat} (hm : GlobalBadMinimum m) :
    Reduced116 m := by
  exact ⟨global_bad_minimum_reduced34 A hm,
    global_bad_minimum_not_closed1024 hm⟩

end CollatzReducedFrontier
