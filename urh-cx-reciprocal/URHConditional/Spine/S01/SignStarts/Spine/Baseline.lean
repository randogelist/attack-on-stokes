import URHConditional.Spine.S01.SignStarts.Spine.Core

/-!
Quantitative positivity of the real harmonic kernel. The Cauchy elimination
and the scaled tail estimate follow S01.Harmonic. Keeping the Cauchy term
in each increment and telescoping gives the factor 11/18 for the mass.
-/

set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace URHConditional.S01Core.SignStarts
namespace Baseline

variable {m : ℕ}

def cform (x v : Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin m, v i * (1 / (x i + x j)) * v j

def hform (x s v : Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin m, v i * ((s i + s j) / (x i + x j)) * v j

/-- Eliminate a coordinate by a rank-one identity. -/
theorem cauchy_psd (x : Fin m → ℝ) (hx : ∀ i, 0 < x i) (v : Fin m → ℝ) :
    0 ≤ cform x v := by
  suffices all : ∀ S : Finset (Fin m), ∀ w : Fin m → ℝ,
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

/-- A rational function minorizing the summed Cauchy coefficients. -/
def F (t : ℝ) : ℝ := 1/t + 2/(9*t^2)

theorem F_step (t : ℝ) (ht : 1 ≤ t) :
    F t - F (t+1) ≤ 1 / (t * (t + 1/2)) := by
  have ht0 : 0 < t := by linarith
  have he : 1 / (t * (t + 1/2)) - (F t - F (t+1)) =
      (t-1)*(t+2) / (9*t^2*(t+1)^2*(2*t+1)) := by
    unfold F
    field_simp <;> ring
  rw [← sub_nonneg, he]
  exact div_nonneg (mul_nonneg (sub_nonneg.mpr ht) (by positivity)) (by positivity)

theorem F_bound (t : ℝ) (ht : 1 ≤ t) : t * F t ≤ 2 := by
  have ht0 : 0 < t := by linarith
  have he : t * F t = 1 + 2/(9*t) := by
    unfold F
    field_simp <;> ring
  have h : 2/(9*t) ≤ 1 := by
    rw [div_le_iff₀ (by positivity : 0 < 9*t)]
    linarith
  rw [he]
  linarith

theorem term_lower (x : Fin m → ℝ) (hx : ∀ i, 0 < x i) (v : Fin m → ℝ)
    (t : ℝ) (ht1 : 1 ≤ t) :
    (F t - F (t+1)) * cform x v ≤
      hform x (fun i => 1 / t - 1 / (x i + (t + 1/2))) v := by
  have ht : 0 < t := by linarith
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
    have eq (z : ℝ) (hz : 0 < z) :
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
  change _ ≤ hform x (fun i => 1/t - 1/(x i+a)) v
  rw [eq]
  have h1 := mul_le_mul_of_nonneg_right (F_step t ht1) (cauchy_psd x hx v)
  have h2 := mul_nonneg (show 0 ≤ 2/a by positivity) (cauchy_psd x hx u)
  exact le_trans h1 (le_trans (le_add_of_nonneg_right (sq_nonneg _))
    (le_add_of_nonneg_right h2))

def realH (n : ℕ) : ℝ := harmonic n

theorem hstep (n : ℕ) : realH (n+1) = realH n + 1/((n : ℝ)+1) := by
  have he : harmonic (n+1) = harmonic n + 1/((n : ℚ)+1) := by
    have hi : Finset.Icc 1 (n+1) = insert (n+1) (Finset.Icc 1 n) := by
      ext a
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    have hn : n+1 ∉ Finset.Icc 1 n := by simp
    unfold harmonic
    rw [hi, Finset.sum_insert hn, Nat.cast_add, Nat.cast_one, add_comm]
  unfold realH
  rw [he]
  push_cast
  <;> rfl

theorem htail (n s : ℕ) :
    0 ≤ realH (n+s) - realH n ∧
    ((n : ℝ)+1) * (realH (n+s) - realH n) ≤ (s : ℝ) := by
  induction s with
  | zero => simp
  | succ s ih =>
      change 0 ≤ realH (n+(s+1)) - realH n ∧
        ((n : ℝ)+1) * (realH (n+(s+1)) - realH n) ≤ ((s+1 : ℕ) : ℝ)
      rw [← Nat.add_assoc, hstep (n+s)]
      push_cast
      have hp : (0 : ℝ) < n + (s : ℝ) + 1 := by positivity
      have hb : ((n : ℝ)+1) * (1 / (n + (s : ℝ) + 1)) ≤ 1 := by
        rw [← mul_div_assoc, mul_one, div_le_iff₀ hp]
        linarith [Nat.cast_nonneg (α := ℝ) s]
      constructor
      · linarith only [ih.1, one_div_pos.mpr hp]
      · linarith only [ih.2, hb]

theorem hform_add (x s t v : Fin m → ℝ) :
    hform x (fun i => s i + t i) v = hform x s v + hform x t v := by
  unfold hform
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

def node (i : Fin m) : ℝ := 11/2 + (i.val : ℝ)
def tailH (n : ℕ) (i : Fin m) : ℝ :=
  realH (n + (6+i.val)) - realH n
def truncH (n : ℕ) (i : Fin m) : ℝ :=
  realH (6+i.val) - tailH n i

theorem node_pos (i : Fin m) : 0 < node i := by
  unfold node
  positivity

theorem trunc_lower (v : Fin m → ℝ) (n : ℕ) :
    (F 1 - F ((n : ℝ)+1)) * cform node v ≤ hform node (truncH n) v := by
  induction n with
  | zero =>
      have hz : realH 0 = 0 := by
        have he : Finset.Icc 1 0 = (∅ : Finset ℕ) := by
          ext i
          simp [Finset.mem_Icc] <;> omega
        simp [realH, harmonic, he]
      simp [hform, truncH, tailH, hz]
  | succ n ih =>
      let t := (n : ℝ) + 1
      let f (i : Fin m) := 1/t - 1/(node i + (t + 1/2))
      have he : (truncH (n+1) : Fin m → ℝ) = fun i => truncH n i + f i := by
        funext i
        unfold truncH tailH
        rw [show n+1+(6+i.val) = (n+(6+i.val))+1 by omega,
          hstep (n+(6+i.val)), hstep n]
        dsimp only [f, node, t]
        push_cast
        ring
      rw [he, hform_add]
      have ht : 1 ≤ t := le_add_of_nonneg_left (Nat.cast_nonneg n)
      have hh : (F t - F (t+1)) * cform node v ≤ hform node f v :=
        term_lower node node_pos v t ht
      push_cast
      dsimp only [t] at hh
      linarith only [ih, hh]

def cost (v : Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin m, |v i| *
    (((6+i.val : ℕ) : ℝ) + ((6+j.val : ℕ) : ℝ)) * |v j|

/-- A fixed majorant for the scaled remainder form. -/
theorem tail_cost (v : Fin m → ℝ) (n : ℕ) :
    -cost v ≤ ((n : ℝ)+1) * hform node (tailH n) v := by
  let A := (n : ℝ) + 1
  have ha : 0 < A := by dsimp [A]; positivity
  have hh (i : Fin m) : 0 ≤ tailH n i ∧ A * tailH n i ≤ ((6+i.val : ℕ) : ℝ) :=
    htail n (6+i.val)
  unfold cost hform
  rw [← Finset.sum_neg_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.sum_neg_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  let B : ℝ := ((6+i.val : ℕ) : ℝ) + ((6+j.val : ℕ) : ℝ)
  let F : ℝ := A * (tailH n i + tailH n j) / (node i + node j)
  have hn : (1 : ℝ) ≤ node i + node j := by
    unfold node
    linarith [Nat.cast_nonneg (α := ℝ) i.val, Nat.cast_nonneg (α := ℝ) j.val]
  have hp : (0 : ℝ) < node i + node j := by linarith
  have hf : 0 ≤ F := div_nonneg
    (mul_nonneg ha.le (add_nonneg (hh i).1 (hh j).1)) hp.le
  have hb : F ≤ B := by
    apply (div_le_iff₀ hp).mpr
    rw [mul_add]
    refine le_trans (add_le_add (hh i).2 (hh j).2) ?_
    exact le_mul_of_one_le_right
      (add_nonneg (Nat.cast_nonneg (6+i.val)) (Nat.cast_nonneg (6+j.val))) hn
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

theorem hform_lower (v : Fin m → ℝ) :
    F 1 * cform node v ≤ hform node (fun i => realH (6+i.val)) v := by
  let s (i : Fin m) := realH (6+i.val)
  change F 1 * cform node v ≤ hform node s v
  by_contra bad
  have hgap : 0 < F 1 * cform node v - hform node s v :=
    sub_pos.mpr (lt_of_not_ge bad)
  obtain ⟨n, hn⟩ := exists_nat_gt
    ((cost v + 2 * cform node v) / (F 1 * cform node v - hform node s v))
  have hbig := (div_lt_iff₀ hgap).mp hn
  have he : s = fun i => truncH n i + tailH n i := by
    funext i
    simp [s, truncH]
  have hcomp : hform node s v =
      hform node (truncH n) v + hform node (tailH n) v := by
    rw [he, hform_add]
  have ha : 1 ≤ (n : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hco := mul_le_mul_of_nonneg_right (F_bound _ ha) (cauchy_psd node node_pos v)
  have hsc := mul_le_mul_of_nonneg_left (trunc_lower v n) (show 0 ≤ (n : ℝ)+1 by positivity)
  have hid := congrArg (fun z : ℝ => ((n : ℝ)+1) * z) hcomp
  linarith only [hgap, hbig, hco, hsc, hid, tail_cost v n]

theorem node_sum (i j : Fin m) :
    node i + node j = 11 + (i.val : ℝ) + (j.val : ℝ) := by
  unfold node
  ring

theorem mass_eq (w : Fin m → ℤ) :
    mass w = 2 * cform node (fun i => (w i : ℝ)) := by
  unfold mass formR cform
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [node_sum]
  ring

end Baseline

variable {m : ℕ}

theorem mass_nonneg (w : Fin m → ℤ) : 0 ≤ mass w := by
  rw [Baseline.mass_eq]
  exact mul_nonneg (by norm_num) (Baseline.cauchy_psd _ Baseline.node_pos _)

theorem harmonic_lower_strong (w : Fin m → ℤ) :
    (11/18 : ℝ) * mass w ≤ formR H w := by
  have h := Baseline.hform_lower (fun i => (w i : ℝ))
  have hf : Baseline.F 1 = (11/18 : ℝ) * 2 := by norm_num [Baseline.F]
  rw [Baseline.mass_eq, ← mul_assoc, ← hf]
  simpa only [Baseline.hform, Baseline.node_sum, Baseline.realH, formR, H] using h

theorem harmonic_lower (w : Fin m → ℤ) :
    (611/1000 : ℝ) * mass w ≤ formR H w :=
  le_trans (mul_le_mul_of_nonneg_right (by norm_num : (611/1000 : ℝ) ≤ 11/18)
    (mass_nonneg w)) (harmonic_lower_strong w)

end URHConditional.S01Core.SignStarts
end

#print axioms URHConditional.S01Core.SignStarts.mass_nonneg
#print axioms URHConditional.S01Core.SignStarts.harmonic_lower
