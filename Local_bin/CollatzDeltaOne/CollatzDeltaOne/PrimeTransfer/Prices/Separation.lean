import CollatzDeltaOne.PrimeTransfer.Prices.Certified

/-!
A shortcut can skip an ordinary iterate of the form 3q+1. One more
shortcut step from that iterate returns to the shortcut orbit. Thus
separation of the prefix endpoints suffices for ordinary separation
of the receivers attached by fixed-length suffixes.
-/
namespace CollatzDeltaOne.PrimeTransfer.Prices
open CollatzAP Finset
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

private theorem after_step (q : ℕ) :
    H (CollatzDensity.C q) = H q ∨ H (CollatzDensity.C q) = H (H q) := by
  by_cases he : q % 2 = 0
  · right
    have hc : CollatzDensity.C q = H q := by simp [CollatzDensity.C, H, he]
    rw [hc]
  · left
    have h3 : (3*q+1) % 2 = 0 := by omega
    have hc : CollatzDensity.C q = 3*q+1 := by simp [CollatzDensity.C, he]
    rw [hc]
    simp only [H, if_neg he, if_pos h3]

private theorem after_ordinary (k t : ℕ) :
    ∃ n : ℕ, 1 ≤ n ∧ orbit n t = H (CollatzDensity.ordinaryOrbit k t) := by
  induction k with
  | zero => exact ⟨1, le_rfl, rfl⟩
  | succ k ih =>
    obtain ⟨n, hn, he⟩ := ih
    change ∃ m : ℕ, 1 ≤ m ∧ orbit m t =
      H (CollatzDensity.C (CollatzDensity.ordinaryOrbit k t))
    rcases after_step (CollatzDensity.ordinaryOrbit k t) with h | h
    · exact ⟨n, hn, he.trans h.symm⟩
    · exact ⟨n+1, by omega, (orbit_succ n t).trans ((congrArg H he).trans h.symm)⟩

/-- A positive number of shortcut steps from the start reaches the
first shortcut iterate of the ordinary target. -/
theorem shortcut_after_predecessor {s t : ℕ} (h : CollatzDensity.Predecessor s t) :
    ∃ n ≥ 1, orbit n t = orbit 1 s := by
  obtain ⟨_, k, hk⟩ := h
  rw [← hk]
  exact after_ordinary k t

/-- The suffix has positive length, so the possible skipped iterate is
absorbed before the two prefix endpoints are compared. -/
theorem receivers_separate {P : Finset ℕ} {r : ℕ → ℕ}
    (h : ∀ x ∈ P, orbit 17416 (r x) = x)
    (hsep : ∀ x ∈ P, ∀ y ∈ P, ∀ n : ℕ, orbit n x = y → x = y) :
    ∀ t ∈ P.image r, ∀ s ∈ P.image r, CollatzDensity.Predecessor s t → t = s := by
  intro t ht s hs hreach
  obtain ⟨x, hx, rfl⟩ := mem_image.mp ht
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hs
  obtain ⟨n, hn, he⟩ := shortcut_after_predecessor hreach
  apply congrArg r
  apply hsep x hx y hy (n-1)
  calc
    orbit (n-1) x = orbit (n-1) (orbit 17416 (r x)) :=
      congrArg (orbit (n-1)) (h x hx).symm
    _ = orbit (n-1+17416) (r x) := (orbit_add _ _ _).symm
    _ = orbit (17415+n) (r x) := by rw [show n-1+17416 = 17415+n by omega]
    _ = orbit 17415 (orbit n (r x)) := orbit_add _ _ _
    _ = orbit 17415 (orbit 1 (r y)) := congrArg (orbit 17415) he
    _ = orbit 17416 (r y) := (orbit_add 17415 1 (r y)).symm
    _ = y := h y hy

#print axioms shortcut_after_predecessor
#print axioms receivers_separate

end CollatzDeltaOne.PrimeTransfer.Prices
