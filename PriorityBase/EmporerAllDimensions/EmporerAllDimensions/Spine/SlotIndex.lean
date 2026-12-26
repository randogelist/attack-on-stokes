import EmporerAllDimensions.Spine.PeriodicSplit
import Spine.Bridges.DomainFrechetIsomorphism
import Mathlib.Data.Nat.Pairing
import Mathlib.SetTheory.Cardinal.SchroederBernstein

/-! A polynomially controlled numbering of the independent real coordinates.
Both signs of a frequency are used. The two real numbers at opposite signs
encode one complex number. The numbering need not preserve sign. -/
set_option autoImplicit false
noncomputable section
namespace EmporerAllDimensions.SlotIndex

open AttackOnStokes.Bridges.D2_TORUS
open AttackOnStokes.Bridges.DomainFrechetIsomorphism
open PeriodicSplit
open scoped BigOperators

private def tag : ℤ → ℕ
  | .ofNat n => 2 * n
  | .negSucc n => 2 * n + 1

private theorem tag_inj : Function.Injective tag := by
  rintro (u | u) (v | v) h <;> simp only [tag] at h
  · exact congrArg Int.ofNat (show u = v by omega)
  · omega
  · omega
  · exact congrArg Int.negSucc (show u = v by omega)

private theorem tag_bounds (z : ℤ) : z.natAbs ≤ tag z ∧ tag z ≤ 2 * z.natAbs := by
  cases z <;> simp [tag] <;> omega

def radius {d : ℕ} (k : Lattice d) : ℕ := 1 + ∑ j, (k j).natAbs

private def code : (d : ℕ) → Lattice d → ℕ → ℕ
  | 0, _, i => i
  | d + 1, k, i => Nat.pair (tag (k 0)) (code d (fun j => k j.succ) i)

private theorem code_inj (d : ℕ) {k l : Lattice d} {i j : ℕ}
    (h : code d k i = code d l j) : k = l ∧ i = j := by
  induction d with
  | zero => exact ⟨Subsingleton.elim _ _, h⟩
  | succ d ih =>
    rw [code, code, Nat.pair_eq_pair] at h
    obtain ⟨ht, he⟩ := ih h.2
    refine ⟨?_, he⟩
    funext r
    refine Fin.cases (tag_inj h.1) (fun u => ?_) r
    exact congrFun ht u

private theorem radius_succ {d : ℕ} (k : Lattice (d+1)) :
    radius k = (k 0).natAbs + radius (fun j : Fin d => k j.succ) := by
  unfold radius
  rw [Fin.sum_univ_succ]
  exact Nat.add_left_comm 1 (k 0).natAbs (∑ j : Fin d, (k j.succ).natAbs)

private theorem code_bounds (d : ℕ) (k : Lattice d) (i : ℕ) :
    radius k ≤ 1 + code d k i ∧
    1 + code d k i ≤ (2 * (i + radius k)) ^ (2 ^ d : ℕ) := by
  induction d with
  | zero => simp [code, radius] <;> omega
  | succ d ih =>
    let l : Lattice d := fun j => k j.succ
    have hr : radius k = (k 0).natAbs + radius l := radius_succ k
    have hl : 1 ≤ radius l := by unfold radius; omega
    obtain ⟨h1,h2⟩ := ih l
    obtain ⟨ht,ht'⟩ := tag_bounds (k 0)
    change radius k ≤ 1 + Nat.pair (tag (k 0)) (code d l i) ∧
      1 + Nat.pair (tag (k 0)) (code d l i) ≤ _
    constructor
    · have hp := Nat.add_le_pair (tag (k 0)) (code d l i)
      omega
    · have hu : 1 + tag (k 0) ≤ (2 * (i + radius k)) ^ (2 ^ d : ℕ) := by
        have ha : 1 + tag (k 0) ≤ 2 * (i + radius k) := by omega
        exact ha.trans (le_self_pow₀ (by omega) (by positivity))
      have hv : 1 + code d l i ≤ (2 * (i + radius k)) ^ (2 ^ d : ℕ) :=
        h2.trans (Nat.pow_le_pow_left (by omega) _)
      have hm : max (tag (k 0)) (code d l i) + 1 ≤ (2 * (i + radius k)) ^ (2 ^ d : ℕ) := by
        omega
      rw [pow_succ 2 d, pow_mul, Nat.add_comm 1 (Nat.pair _ _)]
      exact le_trans (Nat.succ_le_of_lt (Nat.pair_lt_max_add_one_sq (tag (k 0)) (code d l i)))
        (Nat.pow_le_pow_left hm 2)

variable {d : ℕ} [NeZero d] (P : Primes d)

def allowed (g : P.Index) (i : Fin d) : Prop :=
  g ≠ 1 ∧ i ≠ pivot (P.valuation g)

abbrev Slot := {p : P.Index × Fin d // allowed P p.1 p.2}

private def number (s : Slot P) : ℕ := code d (P.valuation s.val.1) s.val.2.val

private theorem number_inj : Function.Injective (number P) := by
  intro u v h
  obtain ⟨hk, hi⟩ := code_inj d (k := P.valuation u.val.1) (l := P.valuation v.val.1)
    (i := u.val.2.val) (j := v.val.2.val) h
  exact Subtype.ext (Prod.ext (P.index.symm.injective hk) (Fin.ext hi))

private def diagonal (d n : ℕ) : Lattice d := fun _ => ((n + 1 : ℕ) : ℤ)

private theorem diagonal_ne (n : ℕ) : diagonal d n ≠ 0 := by
  intro h
  exact Nat.succ_ne_zero n (congrArg Int.natAbs (congrFun h (0 : Fin d)))

private theorem other_exists (hd : 2 ≤ d) (j : Fin d) : ∃ i : Fin d, i ≠ j := by
  by_cases h : j.val = 0
  · exact ⟨⟨1, hd⟩, fun he => by have := congrArg Fin.val he; simp [h] at this⟩
  · exact ⟨0, fun he => h (by simpa using congrArg Fin.val he.symm)⟩

private def seed (hd : 2 ≤ d) (n : ℕ) : Slot P := by
  let k := diagonal d n
  let h := other_exists hd (pivot k)
  refine ⟨(P.index k, h.choose), ?_, ?_⟩
  · change P.index k ≠ 1
    rw [← P.index_zero]
    exact fun e => diagonal_ne n (P.index.injective e)
  · change h.choose ≠ pivot (P.valuation (P.index k))
    rw [P.valuation_index]
    exact h.choose_spec

private theorem seed_val (hd : 2 ≤ d) (n : ℕ) :
    P.valuation (seed P hd n).val.1 = diagonal d n := P.valuation_index _

private theorem seed_inj (hd : 2 ≤ d) : Function.Injective (seed P hd) := by
  intro m n h
  have he : diagonal d m = diagonal d n := by
    rw [← seed_val P hd m, ← seed_val P hd n, h]
  simpa [diagonal] using congrFun he (0 : Fin d)

private def Fits (s : Slot P) (n : ℕ) : Prop :=
  1 + n ≤ (2 * (1 + d) * radius (P.valuation s.val.1)) ^ (2 ^ d : ℕ) ∧
  radius (P.valuation s.val.1) ≤ (1 + d) * (1 + n)

private theorem fits_number (s : Slot P) : Fits P s (number P s) := by
  let k := P.valuation s.val.1
  obtain ⟨hl,hu⟩ := code_bounds d k s.val.2.val
  have hr : 1 ≤ radius k := by unfold radius; omega
  constructor
  · refine hu.trans (Nat.pow_le_pow_left ?_ _)
    have h := Nat.mul_le_mul_left d hr
    have hi := s.val.2.isLt
    change 2 * (s.val.2.val + radius k) ≤ 2 * (1 + d) * radius k
    rw [mul_assoc, add_mul, one_mul]
    omega
  · exact hl.trans (le_mul_of_one_le_left (Nat.zero_le _) (by omega))

private theorem fits_seed (hd : 2 ≤ d) (n : ℕ) : Fits P (seed P hd n) n := by
  have hr : radius (P.valuation (seed P hd n).val.1) = 1 + d * (n + 1) := by
    rw [seed_val]
    change 1 + (∑ _ : Fin d, (n + 1 : ℕ)) = 1 + d * (n + 1)
    simp
  unfold Fits
  rw [hr]
  constructor
  · have h : n+1 ≤ d * (n+1) := le_mul_of_one_le_left (Nat.zero_le _) (by omega)
    have ht : 1+n ≤ 2 * (1+d) * (1 + d * (n+1)) :=
      le_trans (by omega : 1 + n ≤ 1 + d * (n+1))
        (le_mul_of_one_le_left (Nat.zero_le _) (by omega))
    exact ht.trans (le_self_pow₀ (by omega) (by positivity))
  · rw [add_mul, one_mul, Nat.add_comm 1 n]
    omega

/-- Both injections satisfy the same two growth bounds. The relation form
of Schröder–Bernstein keeps those bounds when passing to a bijection. -/
private theorem exists_numbering (hd : 2 ≤ d) :
    ∃ e : Slot P ≃ ℕ, ∀ s, Fits P s (e s) := by
  obtain ⟨f, hf, hr⟩ := Function.Embedding.schroeder_bernstein_of_rel
    (number_inj P) (seed_inj P hd) (Fits P) (fits_number P) (fits_seed P hd)
  exact ⟨Equiv.ofBijective f hf, hr⟩

def numbering (hd : 2 ≤ d) : Slot P ≃ ℕ := (exists_numbering P hd).choose

private theorem cast_radius (k : Lattice d) :
    (radius k : ℝ) = 1 + ∑ j, |(k j : ℝ)| := by
  simp only [radius, Nat.cast_add, Nat.cast_one, Nat.cast_sum, Nat.cast_natAbs, Int.cast_abs]

def cost (d m : ℕ) : ℝ := (2 * (1 + (d : ℝ))) ^ (2 ^ d * m : ℕ)

theorem rapid_bound (hd : 2 ≤ d) (m : ℕ) (s : Slot P) :
    rapidWeight m (numbering P hd s) ≤ cost d m * Primes.weight (2 ^ d * m) (P.valuation s.val.1) := by
  have h := ((exists_numbering P hd).choose_spec s).1
  have h' : (1 : ℝ) + (numbering P hd s : ℝ) ≤
      (2 * (1 + (d : ℝ)) * (radius (P.valuation s.val.1) : ℝ)) ^ (2 ^ d : ℕ) := by
    unfold numbering
    exact_mod_cast h
  rw [cast_radius] at h'
  unfold rapidWeight cost Primes.weight
  simpa only [← pow_mul, mul_pow] using pow_le_pow_left₀ (by positivity) h' m

theorem lattice_bound (hd : 2 ≤ d) (m : ℕ) (s : Slot P) :
    Primes.weight m (P.valuation s.val.1) ≤ (1 + (d : ℝ)) ^ m * rapidWeight m (numbering P hd s) := by
  have h := ((exists_numbering P hd).choose_spec s).2
  have h' : (radius (P.valuation s.val.1) : ℝ) ≤
      (1 + (d : ℝ)) * (1 + (numbering P hd s : ℝ)) := by
    unfold numbering
    exact_mod_cast h
  rw [cast_radius] at h'
  unfold rapidWeight Primes.weight
  simpa only [mul_pow] using pow_le_pow_left₀ (by positivity) h' m

end EmporerAllDimensions.SlotIndex
end
