import Mathlib.Data.Nat.PadicValNat
import Mathlib.Logic.Function.Iterate

/- Concrete positive-integer Collatz dynamics. No research hypotheses. -/
namespace CollatzAV

def ordinary (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else 3 * n + 1
def oddPart (n : ℕ) : ℕ := n.divMaxPow 2
def syracuse (u : ℕ) : ℕ := oddPart (3 * u + 1)
def valuation (u : ℕ) : ℕ := padicValNat 2 (3 * u + 1)
def orbit (t n : ℕ) : ℕ := syracuse^[t] (oddPart n)
def Terminates (n : ℕ) : Prop := ∃ t, orbit t n = 1
def Bad (n : ℕ) : Prop := 0 < n ∧ ¬ Terminates n
def OrdinaryTerminates (n : ℕ) : Prop := ∃ t, ordinary^[t] n = 1
def CollatzConjecture : Prop := ∀ n, 0 < n → OrdinaryTerminates n

theorem oddPart_factor (n : ℕ) : 2 ^ padicValNat 2 n * oddPart n = n :=
  Nat.pow_padicValNat_mul_divMaxPow 2 n

theorem oddPart_pos {n : ℕ} (hn : 0 < n) : 0 < oddPart n := by
  have h := oddPart_factor n
  by_contra hnot
  have hz : oddPart n = 0 := by omega
  rw [hz, mul_zero] at h
  omega

theorem oddPart_le {n : ℕ} (hn : 0 < n) : oddPart n ≤ n := by
  apply Nat.le_of_dvd hn
  exact ⟨2 ^ padicValNat 2 n, by simpa [Nat.mul_comm] using (oddPart_factor n).symm⟩

theorem oddPart_not_dvd {n : ℕ} (hn : 0 < n) : ¬ 2 ∣ oddPart n :=
  Nat.not_dvd_divMaxPow (by omega) (by omega)

theorem oddPart_of_not_dvd {n : ℕ} (hn : ¬ 2 ∣ n) : oddPart n = n := by
  simp [oddPart, Nat.divMaxPow, Nat.maxPowDvdDiv_of_not_dvd hn]

@[simp] theorem oddPart_one : oddPart 1 = 1 := by simp [oddPart]
@[simp] theorem oddPart_double (n : ℕ) : oddPart (2 * n) = oddPart n := by
  simp [oddPart, Nat.divMaxPow_base_mul]

theorem syracuse_pos (n : ℕ) : 0 < syracuse n := oddPart_pos (by omega)
theorem syracuse_not_dvd (n : ℕ) : ¬ 2 ∣ syracuse n := oddPart_not_dvd (by omega)
@[simp] theorem syracuse_one : syracuse 1 = 1 := by
  change oddPart (2 ^ 2) = 1
  exact Nat.divMaxPow_base_pow (by decide : (2 : ℕ) ≠ 0) 2
@[simp] theorem valuation_one : valuation 1 = 2 := by
  change padicValNat 2 (2 ^ 2) = 2
  exact padicValNat_base_pow (by decide : 1 < (2 : ℕ)) 2

theorem valuation_seam (u : ℕ) :
    2 ^ valuation u * syracuse u = 3 * u + 1 := oddPart_factor _

@[simp] theorem orbit_zero (n : ℕ) : orbit 0 n = oddPart n := rfl
@[simp] theorem orbit_succ (t n : ℕ) : orbit (t + 1) n = syracuse (orbit t n) := by
  exact Function.iterate_succ_apply' syracuse t (oddPart n)

theorem orbit_pos {n : ℕ} (hn : 0 < n) (t : ℕ) : 0 < orbit t n := by
  induction t with
  | zero => exact oddPart_pos hn
  | succ t ih => simpa using syracuse_pos (orbit t n)

theorem orbit_not_dvd {n : ℕ} (hn : 0 < n) (t : ℕ) : ¬ 2 ∣ orbit t n := by
  cases t with
  | zero => exact oddPart_not_dvd hn
  | succ t => simpa using syracuse_not_dvd (orbit t n)

theorem orbit_nonterminal_ge_three {n t : ℕ} (hn : 0 < n)
    (h : orbit t n ≠ 1) : 3 ≤ orbit t n := by
  have hp := orbit_pos hn t
  have hd := orbit_not_dvd hn t
  rw [Nat.dvd_iff_mod_eq_zero] at hd
  omega

theorem orbit_after_one {n t : ℕ} (h : orbit t n = 1) (k : ℕ) :
    orbit (t + k) n = 1 := by
  induction k with
  | zero => simpa using h
  | succ k ih => rw [← Nat.add_assoc, orbit_succ, ih, syracuse_one]

def Reaches (f : ℕ → ℕ) (a b : ℕ) : Prop := ∃ t, f^[t] a = b

theorem reaches_refl (f : ℕ → ℕ) (n : ℕ) : Reaches f n n := ⟨0, rfl⟩
theorem reaches_step (f : ℕ → ℕ) (n : ℕ) : Reaches f n (f n) := ⟨1, rfl⟩
theorem reaches_trans {f : ℕ → ℕ} {a b c : ℕ}
    (h : Reaches f a b) (g : Reaches f b c) : Reaches f a c := by
  obtain ⟨t, ht⟩ := h
  obtain ⟨s, hs⟩ := g
  exact ⟨s + t, by rw [Function.iterate_add_apply, ht, hs]⟩

@[simp] theorem ordinary_double (n : ℕ) : ordinary (2 * n) = n := by
  simp [ordinary]

theorem ordinary_pow_two_reaches (k n : ℕ) : Reaches ordinary (2 ^ k * n) n := by
  induction k with
  | zero => simpa using reaches_refl ordinary n
  | succ k ih =>
    have h : ordinary (2 ^ (k + 1) * n) = 2 ^ k * n := by
      rw [pow_succ]
      simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using ordinary_double (2 ^ k * n)
    exact reaches_trans (h ▸ reaches_step ordinary (2 ^ (k + 1) * n)) ih

theorem ordinary_reaches_oddPart (n : ℕ) : Reaches ordinary n (oddPart n) := by
  have h := ordinary_pow_two_reaches (padicValNat 2 n) (oddPart n)
  simpa [oddPart_factor] using h

theorem ordinary_reaches_syracuse {u : ℕ} (hu : ¬ 2 ∣ u) :
    Reaches ordinary u (syracuse u) := by
  have hm : u % 2 ≠ 0 := by simpa [Nat.dvd_iff_mod_eq_zero] using hu
  have hs : ordinary u = 3 * u + 1 := by simp [ordinary, hm]
  exact reaches_trans (hs ▸ reaches_step ordinary u) (ordinary_reaches_oddPart _)

theorem ordinary_reaches_orbit {n : ℕ} (hn : 0 < n) (t : ℕ) :
    Reaches ordinary n (orbit t n) := by
  induction t with
  | zero => exact ordinary_reaches_oddPart n
  | succ t ih =>
    exact reaches_trans ih (by simpa using ordinary_reaches_syracuse (orbit_not_dvd hn t))

theorem normalize_ordinary_step (n : ℕ) :
    Reaches syracuse (oddPart n) (oddPart (ordinary n)) := by
  by_cases he : n % 2 = 0
  · have hn : n = 2 * (n / 2) := by omega
    have ho : oddPart n = oddPart (n / 2) := by
      calc
        oddPart n = oddPart (2 * (n / 2)) := congrArg oddPart hn
        _ = oddPart (n / 2) := oddPart_double _
    simpa [ordinary, he, ho] using reaches_refl syracuse (oddPart n)
  · have hd : ¬ 2 ∣ n := by simpa [Nat.dvd_iff_mod_eq_zero] using he
    simpa [ordinary, he, oddPart_of_not_dvd hd, syracuse] using reaches_step syracuse n

theorem normalize_ordinary_orbit (n t : ℕ) :
    Reaches syracuse (oddPart n) (oddPart (ordinary^[t] n)) := by
  induction t with
  | zero => exact reaches_refl syracuse (oddPart n)
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact reaches_trans ih (normalize_ordinary_step _)

theorem terminates_iff_ordinary {n : ℕ} (hn : 0 < n) :
    Terminates n ↔ OrdinaryTerminates n := by
  constructor
  · rintro ⟨t, ht⟩
    simpa [OrdinaryTerminates, Reaches, ht] using ordinary_reaches_orbit hn t
  · rintro ⟨t, ht⟩
    have h := normalize_ordinary_orbit n t
    simpa [Terminates, orbit, Reaches, ht] using h

theorem no_bad_iff_collatz : (∀ n, ¬ Bad n) ↔ CollatzConjecture := by
  constructor
  · intro h n hn
    apply (terminates_iff_ordinary hn).mp
    by_contra ht
    exact h n ⟨hn, ht⟩
  · intro h n hb
    exact hb.2 ((terminates_iff_ordinary hb.1).mpr (h n hb.1))

end CollatzAV
