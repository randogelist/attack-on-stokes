import Mathlib
import Ramanujanse.T3Liouville.Spine.Polynomial

/-!
The polynomial Lie derivative preserves the lower degree bound for a field
vanishing to first order. For a quadratic field the upper degree grows
by at most one per step. The mass majorant keeps every coefficient in
absolute value, including terms that would cancel upon evaluation.
-/

noncomputable section
set_option autoImplicit false

namespace T3Liouville.WA

variable {I : Type}

def deg : Poly I → ℕ
  | .scalar _ => 0
  | .coord _ => 1
  | .add a b => max (deg a) (deg b)
  | .mul a b => deg a + deg b

def mass (R : ℝ) : Poly I → ℝ
  | .scalar c => |c|
  | .coord _ => R
  | .add a b => mass R a + mass R b
  | .mul a b => mass R a * mass R b

def lie (F : I → Poly I) : Poly I → Poly I
  | .scalar _ => .scalar 0
  | .coord i => F i
  | .add a b => .add (lie F a) (lie F b)
  | .mul a b => .add (.mul (lie F a) b) (.mul a (lie F b))

def iter (F : I → Poly I) (p : Poly I) : ℕ → Poly I
  | 0 => p
  | k + 1 => lie F (iter F p k)

theorem mass_nonneg {R : ℝ} (hR : 0 ≤ R) (p : Poly I) : 0 ≤ mass R p := by
  induction p with
  | scalar c => exact abs_nonneg c
  | coord i => exact hR
  | add a b ha hb => exact add_nonneg ha hb
  | mul a b ha hb => exact mul_nonneg ha hb

theorem eval_lie (F : I → Poly I) (p : Poly I) (x : I → ℝ) :
    (lie F p).eval x = p.diff x (fun i => (F i).eval x) := by
  induction p with
  | scalar c => rfl
  | coord i => rfl
  | add a b ha hb => simp only [lie, Poly.eval, Poly.diff, ha, hb]
  | mul a b ha hb => simp only [lie, Poly.eval, Poly.diff, ha, hb]

theorem order_lie {F : I → Poly I} (hF : ∀ i, 1 ≤ (F i).order) (p : Poly I) :
    p.order ≤ (lie F p).order := by
  induction p with
  | scalar c => exact Nat.zero_le _
  | coord i => exact hF i
  | add a b ha hb =>
    change min a.order b.order ≤ min (lie F a).order (lie F b).order
    exact le_min ((min_le_left _ _).trans ha) ((min_le_right _ _).trans hb)
  | mul a b ha hb =>
    change a.order + b.order ≤
      min ((lie F a).order + b.order) (a.order + (lie F b).order)
    exact le_min (add_le_add ha le_rfl) (add_le_add le_rfl hb)

theorem deg_lie {F : I → Poly I} (hF : ∀ i, deg (F i) ≤ 2) (p : Poly I) :
    deg (lie F p) ≤ deg p + 1 := by
  induction p with
  | scalar c => exact Nat.zero_le _
  | coord i => exact hF i
  | add a b ha hb =>
    change max (deg (lie F a)) (deg (lie F b)) ≤ max (deg a) (deg b) + 1
    exact max_le (ha.trans (Nat.add_le_add_right (le_max_left _ _) 1))
      (hb.trans (Nat.add_le_add_right (le_max_right _ _) 1))
  | mul a b ha hb =>
    change max (deg (lie F a) + deg b) (deg a + deg (lie F b)) ≤ deg a + deg b + 1
    apply max_le <;> omega

theorem mass_lie {F : I → Poly I} {R K : ℝ} (hR : 1 ≤ R) (hK : 0 ≤ K)
    (hF : ∀ i, mass R (F i) ≤ K) (p : Poly I) :
    mass R (lie F p) ≤ K * (deg p : ℝ) * mass R p := by
  have hR₀ : 0 ≤ R := zero_le_one.trans hR
  induction p with
  | scalar c => simp [lie, deg, mass]
  | coord i =>
    have hKR : K ≤ K * R := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hR hK
    simpa only [lie, deg, mass, Nat.cast_one, mul_one] using (hF i).trans hKR
  | add a b ha hb =>
    change mass R (lie F a) + mass R (lie F b) ≤
      K * ((max (deg a) (deg b) : ℕ) : ℝ) * (mass R a + mass R b)
    have hda : (deg a : ℝ) ≤ ((max (deg a) (deg b) : ℕ) : ℝ) :=
      Nat.cast_le.mpr (le_max_left _ _)
    have hdb : (deg b : ℝ) ≤ ((max (deg a) (deg b) : ℕ) : ℝ) :=
      Nat.cast_le.mpr (le_max_right _ _)
    rw [mul_add]
    exact add_le_add
      (ha.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hda hK)
        (mass_nonneg hR₀ a)))
      (hb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdb hK)
        (mass_nonneg hR₀ b)))
  | mul a b ha hb =>
    change mass R (lie F a) * mass R b + mass R a * mass R (lie F b) ≤
      K * ((deg a + deg b : ℕ) : ℝ) * (mass R a * mass R b)
    calc
      _ ≤ K * (deg a : ℝ) * mass R a * mass R b +
          mass R a * (K * (deg b : ℝ) * mass R b) :=
        add_le_add (mul_le_mul_of_nonneg_right ha (mass_nonneg hR₀ b))
          (mul_le_mul_of_nonneg_left hb (mass_nonneg hR₀ a))
      _ = K * ((deg a + deg b : ℕ) : ℝ) * (mass R a * mass R b) := by
        rw [Nat.cast_add]
        ring

private theorem eval_order_bound {R u : ℝ} (hR : 0 ≤ R) (hu : 0 ≤ u) (hu1 : u ≤ 1)
    (p : Poly I) (x : I → ℝ) (hx : ∀ i, |x i| ≤ R * u) :
    |p.eval x| ≤ mass R p * u ^ p.order := by
  induction p with
  | scalar c => simp [Poly.eval, mass, Poly.order]
  | coord i => simpa only [Poly.eval, mass, Poly.order, pow_one] using hx i
  | add a b ha hb =>
    change |a.eval x + b.eval x| ≤ (mass R a + mass R b) * u ^ min a.order b.order
    rw [add_mul]
    have hua := pow_le_pow_of_le_one hu hu1 (min_le_left a.order b.order)
    have hub := pow_le_pow_of_le_one hu hu1 (min_le_right a.order b.order)
    exact (abs_add_le (a.eval x) (b.eval x)).trans (add_le_add
      (ha.trans (mul_le_mul_of_nonneg_left hua (mass_nonneg hR a)))
      (hb.trans (mul_le_mul_of_nonneg_left hub (mass_nonneg hR b))))
  | mul a b ha hb =>
    change |a.eval x * b.eval x| ≤ mass R a * mass R b * u ^ (a.order + b.order)
    rw [abs_mul, pow_add]
    calc
      _ ≤ (mass R a * u ^ a.order) * (mass R b * u ^ b.order) :=
        mul_le_mul ha hb (abs_nonneg _) (mul_nonneg (mass_nonneg hR a) (pow_nonneg hu _))
      _ = mass R a * mass R b * (u ^ a.order * u ^ b.order) := by ring

theorem eval_four {R u : ℝ} (hR : 0 ≤ R) (hu : 0 ≤ u) (hu1 : u ≤ 1)
    (p : Poly I) (hp : 4 ≤ p.order) (x : I → ℝ) (hx : ∀ i, |x i| ≤ R * u) :
    |p.eval x| ≤ mass R p * u ^ 4 :=
  (eval_order_bound hR hu hu1 p x hx).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hu hu1 hp) (mass_nonneg hR p))

end T3Liouville.WA
end
