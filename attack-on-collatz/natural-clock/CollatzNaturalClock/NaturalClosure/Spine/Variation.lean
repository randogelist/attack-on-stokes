import CollatzNaturalClock.NaturalClosure.Spine.Digits
import CollatzNaturalClock.NaturalClosure.Spine.Sample
import CollatzNaturalClock.NaturalClosure.Spine.Uniform

namespace CollatzNaturalClock.BX106d

open CollatzNaturalClock.BX106 CollatzNaturalClock.BX106b

set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable section

def exponent (k : ℕ) : ℝ := phase (bits k) / 8

/-- Scalar comparisons in NC8 and NC14. No evaluation of the very large
    numerical thresholds from the paper is required. -/
structure Scale (B k : ℕ) : Prop where
  length : 1 ≤ (bits k : ℝ)
  square : 32*(bits k : ℝ)^2 ≤ Real.exp (exponent k)
  gaussian : 2*exponent k ≤ (bits k : ℝ)/10000
  barrier : exponent k ≤ 3*(k:ℝ)/40000
  absorb : 2*(P k:ℝ)*cost B k ≤ Real.exp (exponent k)

/-- The finite data still to construct from the actual parity cylinders.
    A group fixes h and δ. The two coefficient lists charge, respectively,
    the frozen comparison and the newly excluded extensions. Multiplicity
    bounds are stated before the Fourier estimate is applied. -/
structure Expansion (f : ℕ → ℝ) (R e B m d k : ℕ) where
  G : Finset ℕ
  window : ℕ → Window f R (bits k) (exponent k)
  w : ℕ → ℝ
  v : ℕ → ℝ
  escape : ℕ → ℝ
  wcap : (∑ g ∈ G, |w g|) ≤ cost B k
  vcap : (∑ g ∈ G, |v g|) ≤ cost B k
  deviation : ∀ g ∈ G, |escape g| ≤ Real.exp (-(3*(k:ℝ)/40000))
  frozen : (m:ℝ) * oscillation B m d k (2^e) =
    (4:ℝ)^m * ∑ g ∈ G, w g * (window g).value
  moving : (m:ℝ) * (removed e B m d k:ℝ) =
    (4:ℝ)^m * ∑ g ∈ G, v g * escape g

private theorem weighted (G : Finset ℕ) (u F : ℕ → ℝ) {A x : ℝ}
    (hu : (∑ g ∈ G, |u g|) ≤ A) (hf : ∀ g ∈ G, |F g| ≤ Real.exp (-x)) :
    |∑ g ∈ G, u g * F g| ≤ A * Real.exp (-x) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hu (Real.exp_pos _).le)
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro g hg
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hf g hg) (abs_nonneg _)

theorem nc14 {f : ℕ → ℝ} {R e B m d k : ℕ} (hf : Descent f R) (hs : Scale B k)
    (a : Expansion f R e B m d k) :
    (P k:ℝ) * |(m:ℝ) * ((mass e B m d k:ℝ) - mass e B m d (k+1))| ≤ (4:ℝ)^m := by
  let F : ℝ := ∑ g ∈ a.G, a.w g * (a.window g).value
  let T : ℝ := ∑ g ∈ a.G, a.v g * a.escape g
  have hF : |F| ≤ cost B k * Real.exp (-exponent k) :=
    weighted a.G a.w (fun g => (a.window g).value) a.wcap
      (fun g _ => (a.window g).bound hf hs.length hs.square hs.gaussian)
  have hT : |T| ≤ cost B k * Real.exp (-exponent k) :=
    weighted a.G a.v a.escape a.vcap fun g hg =>
      (a.deviation g hg).trans (Real.exp_le_exp.mpr (neg_le_neg hs.barrier))
  have hsplit : (m:ℝ) * ((mass e B m d k:ℝ) - mass e B m d (k+1)) =
      (4:ℝ)^m * (F+T) := by
    have hh : (starMass e B m d k:ℝ) = (mass e B m d (k+1):ℝ) + removed e B m d k := by
      rw [advance,Nat.cast_add]
    rw [mul_add]
    change _ = (4:ℝ)^m * (∑ g ∈ a.G, a.w g * (a.window g).value) +
      (4:ℝ)^m * (∑ g ∈ a.G, a.v g * a.escape g)
    rw [← a.frozen,← a.moving,oscillation_eq,hh]
    ring
  have hpay : (P k:ℝ) * |F+T| ≤ 1 := by
    calc
      _ ≤ (P k:ℝ) * (cost B k * Real.exp (-exponent k) +
            cost B k * Real.exp (-exponent k)) :=
        mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hF hT)) (by positivity)
      _ = (2 * (P k:ℝ) * cost B k) * Real.exp (-exponent k) := by ring
      _ ≤ Real.exp (exponent k) * Real.exp (-exponent k) :=
        mul_le_mul_of_nonneg_right hs.absorb (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
  rw [hsplit,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (4:ℝ)^m)]
  calc
    _ = (4:ℝ)^m * ((P k:ℝ) * |F+T|) := by ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) hpay

theorem cleared {f : ℕ → ℝ} {R e B m d k : ℕ} (hf : Descent f R) (hs : Scale B k)
    (a : Expansion f R e B m d k) :
    P k * (m * mass e B m d k) ≤ P k * (m * mass e B m d (k+1)) + 4^m ∧
    P k * (m * mass e B m d (k+1)) ≤ P k * (m * mass e B m d k) + 4^m := by
  let z : ℝ := (m:ℝ) * ((mass e B m d k:ℝ) - mass e B m d (k+1))
  have h : (P k:ℝ) * |z| ≤ (4:ℝ)^m := nc14 hf hs a
  have hp : (0:ℝ) ≤ (P k:ℝ) := by positivity
  have h₁ := (mul_le_mul_of_nonneg_left (le_abs_self z) hp).trans h
  have h₂ := (mul_le_mul_of_nonneg_left (neg_le_abs z) hp).trans h
  unfold z at h₁ h₂
  constructor
  · have hh : (P k:ℝ) * ((m:ℝ) * mass e B m d k) ≤
        (P k:ℝ) * ((m:ℝ) * mass e B m d (k+1)) + 4^m := by linarith only [h₁]
    exact_mod_cast hh
  · have hh : (P k:ℝ) * ((m:ℝ) * mass e B m d (k+1)) ≤
        (P k:ℝ) * ((m:ℝ) * mass e B m d k) + 4^m := by linarith only [h₂]
    exact_mod_cast hh

/-- This is a remaining obligation, with no supplied inhabitant. It
    quantifies over one common primitive envelope for every cut. -/
def Analysis (B J : ℕ) : Prop :=
  ∃ (f : ℕ → ℝ) (R : ℕ), Descent f R ∧
    (∀ k : ℕ, J ≤ k → Scale B k) ∧
    ∀ e m d k : ℕ, d ≤ m → J ≤ k → k < m → Nonempty (Expansion f R e B m d k)

theorem all_cuts {B J : ℕ} (h : Analysis B J) (e m d k : ℕ)
    (hd : d ≤ m) (hk : J ≤ k) (hm : k < m) :
    P k * (m * mass e B m d k) ≤ P k * (m * mass e B m d (k+1)) + 4^m := by
  obtain ⟨f,R,hf,hs,he⟩ := h
  obtain ⟨a⟩ := he e m d k hd hk hm
  exact (cleared hf (hs k hk) a).1

theorem variation {B J : ℕ} (h : Analysis B J) : Variation B 1 J := by
  intro e m d k _ hd hk hm
  rw [one_mul]
  exact all_cuts h e m d k hd.1 hk hm

theorem all_variation {J : ℕ} (h : Analysis 0 J) : BX106g.AllVariation J := by
  intro e m d k hd hk hm
  exact all_cuts h e m d k hd hk hm

end
end CollatzNaturalClock.BX106d
