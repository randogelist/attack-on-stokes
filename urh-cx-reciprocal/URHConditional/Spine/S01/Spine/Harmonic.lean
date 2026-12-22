import URHConditional.Spine.S01.Spine.Descent
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.Ring

/-! Rational positivity of the harmonic part of the frozen grid. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
namespace URHConditional.S01Core
namespace HarmonicAux

variable {m : ℕ}

def cform (x v : Fin m → ℚ) : ℚ :=
  ∑ i : Fin m, ∑ j : Fin m, v i * (1 / (x i + x j)) * v j

def hform (x s v : Fin m → ℚ) : ℚ :=
  ∑ i : Fin m, ∑ j : Fin m, v i * ((s i + s j) / (x i + x j)) * v j

/-- Eliminate a coordinate by a rational rank-one identity. -/
theorem cauchy_psd (x : Fin m → ℚ) (hx : ∀ i, 0 < x i) (v : Fin m → ℚ) :
    0 ≤ cform x v := by
  suffices all : ∀ S : Finset (Fin m), ∀ w : Fin m → ℚ,
      (∀ i, i ∉ S → w i = 0) → 0 ≤ cform x w from
    all Finset.univ v (fun i hi => (hi (Finset.mem_univ _)).elim)
  intro S
  induction S using Finset.induction_on with
  | empty =>
      intro w hw
      have z (i : Fin m) : w i = 0 := hw i (by simp)
      simp [cform, z]
  | @insert k S hk ih =>
      intro w hw
      let a := x k
      let u (i : Fin m) := w i / (x i + a)
      let y (i : Fin m) := (x i - a) * u i
      have ha : 0 < a := hx k
      have hy : 0 ≤ cform x y := by
        apply ih
        intro i hi
        by_cases e : i = k
        · subst i
          simp [y, a]
        · have hz := hw i (by simp [e, hi])
          simp [y, u, hz]
      have entry (i j : Fin m) : w i * (1 / (x i + x j)) * w j =
          2 * a * u i * u j + y i * (1 / (x i + x j)) * y j := by
        have h1 := hx i
        have h2 := hx j
        dsimp only [y, u]
        field_simp <;> ring
      have eq : cform x w = 2 * a * (∑ i, u i)^2 + cform x y := by
        unfold cform
        simp_rw [entry]
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
        ring
      rw [eq]
      exact add_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) hy

/-- One positive summand of the harmonic approximation. -/
theorem term_psd (x : Fin m → ℚ) (hx : ∀ i, 0 < x i) (v : Fin m → ℚ)
    (t : ℚ) (ht : 0 < t) :
    0 ≤ hform x (fun i => 1 / t - 1 / (x i + (t + 1/2))) v := by
  let a := t + 1/2
  have ha : 0 < a := by dsimp [a]; positivity
  let y (i : Fin m) := v i / (x i + a)
  let u (i : Fin m) := x i * y i
  have entry (i j : Fin m) :
      v i * (((1/t - 1/(x i + a)) + (1/t - 1/(x j + a))) / (x i + x j)) * v j =
        (1 / (t*a)) * (v i * (1 / (x i + x j)) * v j) +
        y i * y j + (2 / a) * (u i * (1 / (x i + x j)) * u j) := by
    have h1 := hx i
    have h2 := hx j
    have eq (z : ℚ) (hz : 0 < z) :
        1/t - 1/(z+a) = 1/(2*t*a) + z/(a*(z+a)) := by
      dsimp only [a]
      field_simp <;> ring
    rw [eq _ h1, eq _ h2]
    dsimp only [u, y]
    field_simp <;> ring
  have eq : hform x (fun i => 1/t - 1/(x i+a)) v =
      (1 / (t*a)) * cform x v + (∑ i, y i)^2 + (2 / a) * cform x u := by
    unfold hform cform
    simp_rw [entry]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  change 0 ≤ hform x (fun i => 1/t - 1/(x i+a)) v
  rw [eq]
  exact add_nonneg (add_nonneg
    (mul_nonneg (by positivity) (cauchy_psd x hx v)) (sq_nonneg _))
    (mul_nonneg (by positivity) (cauchy_psd x hx u))

theorem hstep (n : ℕ) :
    harmonic (n+1) = harmonic n + 1/((n : ℚ)+1) := by
  have hi : Finset.Icc 1 (n+1) = insert (n+1) (Finset.Icc 1 n) := by
    ext a
    simp only [Finset.mem_insert, Finset.mem_Icc]
    omega
  have hn : n+1 ∉ Finset.Icc 1 n := by simp
  unfold harmonic
  rw [hi, Finset.sum_insert hn, Nat.cast_add, Nat.cast_one, add_comm]

theorem htail (n s : ℕ) :
    0 ≤ harmonic (n+s) - harmonic n ∧
    ((n : ℚ)+1) * (harmonic (n+s) - harmonic n) ≤ (s : ℚ) := by
  induction s with
  | zero => simp
  | succ s ih =>
      change 0 ≤ harmonic (n+(s+1)) - harmonic n ∧
        ((n : ℚ)+1) * (harmonic (n+(s+1)) - harmonic n) ≤ ((s+1 : ℕ) : ℚ)
      rw [← Nat.add_assoc, hstep (n+s)]
      push_cast
      have hp : (0 : ℚ) < n + (s : ℚ) + 1 := by positivity
      have hb : ((n : ℚ)+1) * (1 / (n + (s : ℚ) + 1)) ≤ 1 := by
        rw [← mul_div_assoc, mul_one, div_le_iff₀ hp]
        linarith [Nat.cast_nonneg (α := ℚ) s]
      constructor
      · linarith only [ih.1, one_div_pos.mpr hp]
      · linarith only [ih.2, hb]

theorem hform_add (x s t v : Fin m → ℚ) :
    hform x (fun i => s i + t i) v = hform x s v + hform x t v := by
  unfold hform
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

def node (i : Fin m) : ℚ := 11/2 + (i.val : ℚ)
def tailH (n : ℕ) (i : Fin m) : ℚ :=
  harmonic (n + (6+i.val)) - harmonic n
def truncH (n : ℕ) (i : Fin m) : ℚ :=
  harmonic (6+i.val) - tailH n i

theorem node_pos (i : Fin m) : 0 < node i := by
  unfold node
  positivity

theorem trunc_psd (v : Fin m → ℚ) (n : ℕ) :
    0 ≤ hform node (truncH n) v := by
  induction n with
  | zero =>
      have hz : harmonic 0 = 0 := by
        have he : Finset.Icc 1 0 = (∅ : Finset ℕ) := by
          ext i
          simp [Finset.mem_Icc] <;> omega
        simp [harmonic, he]
      simp [hform, truncH, tailH, hz]
  | succ n ih =>
      let t := (n : ℚ) + 1
      let f (i : Fin m) := 1/t - 1/(node i + (t + 1/2))
      have he : (truncH (n+1) : Fin m → ℚ) = fun i => truncH n i + f i := by
        funext i
        unfold truncH tailH
        rw [show n+1+(6+i.val) = (n+(6+i.val))+1 by omega,
          hstep (n+(6+i.val)), hstep n]
        dsimp only [f, node, t]
        push_cast
        ring
      rw [he, hform_add]
      exact add_nonneg ih (term_psd node node_pos v t (by dsimp [t]; positivity))

def cost (v : Fin m → ℚ) : ℚ :=
  ∑ i : Fin m, ∑ j : Fin m, |v i| *
    (((6+i.val : ℕ) : ℚ) + ((6+j.val : ℕ) : ℚ)) * |v j|

/-- A fixed rational majorant for the scaled remainder form. -/
theorem tail_cost (v : Fin m → ℚ) (n : ℕ) :
    -cost v ≤ ((n : ℚ)+1) * hform node (tailH n) v := by
  let A := (n : ℚ) + 1
  have ha : 0 < A := by dsimp [A]; positivity
  have hh (i : Fin m) : 0 ≤ tailH n i ∧ A * tailH n i ≤ ((6+i.val : ℕ) : ℚ) :=
    htail n (6+i.val)
  unfold cost hform
  rw [← Finset.sum_neg_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.sum_neg_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  let B : ℚ := ((6+i.val : ℕ) : ℚ) + ((6+j.val : ℕ) : ℚ)
  let F : ℚ := A * (tailH n i + tailH n j) / (node i + node j)
  have hn : (1 : ℚ) ≤ node i + node j := by
    unfold node
    linarith [Nat.cast_nonneg (α := ℚ) i.val, Nat.cast_nonneg (α := ℚ) j.val]
  have hp : (0 : ℚ) < node i + node j := by linarith
  have hf : 0 ≤ F := div_nonneg
    (mul_nonneg ha.le (add_nonneg (hh i).1 (hh j).1)) hp.le
  have hb : F ≤ B := by
    apply (div_le_iff₀ hp).mpr
    rw [mul_add]
    refine le_trans (add_le_add (hh i).2 (hh j).2) ?_
    exact le_mul_of_one_le_right (by dsimp [B]; positivity) hn
  have hab : |v i * F * v j| ≤ |v i| * B * |v j| := by
    rw [abs_mul, abs_mul, abs_of_nonneg hf]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hb (abs_nonneg _)) (abs_nonneg _)
  have he : A * (v i * ((tailH n i + tailH n j) / (node i + node j)) * v j) =
      v i * F * v j := by
    dsimp only [F]
    ring
  change -(|v i| * B * |v j|) ≤ A * (v i * ((tailH n i + tailH n j) / (node i + node j)) * v j)
  rw [he]
  exact (abs_le.mp hab).1

theorem hform_psd (v : Fin m → ℚ) :
    0 ≤ hform node (fun i => harmonic (6+i.val)) v := by
  let s (i : Fin m) := harmonic (6+i.val)
  change 0 ≤ hform node s v
  by_contra bad
  have hn : 0 < -hform node s v := neg_pos.mpr (lt_of_not_ge bad)
  obtain ⟨n, hn'⟩ := exists_nat_gt (cost v / (-hform node s v))
  have hbig := (div_lt_iff₀ hn).mp hn'
  have he : s = fun i => truncH n i + tailH n i := by
    funext i
    simp [s, truncH]
  have hcomp : hform node s v =
      hform node (truncH n) v + hform node (tailH n) v := by
    rw [he, hform_add]
  have hle : hform node (tailH n) v ≤ hform node s v := by
    rw [hcomp]
    exact le_add_of_nonneg_left (trunc_psd v n)
  have hscaled := mul_le_mul_of_nonneg_left hle (show 0 ≤ (n : ℚ)+1 by positivity)
  linarith only [hn, hbig, hscaled, tail_cost v n]

end HarmonicAux

/-- Adding harmonic bias contributes a positive semidefinite kernel. -/
theorem harmonic_psd (m : ℕ) (v : Fin m → ℚ) :
    0 ≤ ∑ i : Fin m, ∑ j : Fin m, v i *
      ((harmonic (6+i.val) + harmonic (6+j.val)) /
        (11 + (i.val : ℚ) + (j.val : ℚ))) * v j := by
  have h := HarmonicAux.hform_psd v
  have he (i j : Fin m) : HarmonicAux.node i + HarmonicAux.node j =
      11 + (i.val : ℚ) + (j.val : ℚ) := by
    unfold HarmonicAux.node
    ring
  simpa only [HarmonicAux.hform, he] using h

end URHConditional.S01Core

#print axioms URHConditional.S01Core.harmonic_psd
