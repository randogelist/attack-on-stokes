import Ramanujanse.T3Liouville.WindowApprox.Spine.Algebra
import Ramanujanse.T3Liouville.main
import Mathlib

/-!
Real polynomial representatives for the native spherical Fourier vector field
and payment rate. All identities hold on the entire array space, including
arrays that do not satisfy the phase constraints.
-/

noncomputable section
set_option autoImplicit false
open SingularClosure
open scoped BigOperators

namespace T3Liouville.WA
namespace FourierEncoding

/-- Every monomial of the representative has degree between lo and hi. -/
def RealRep (lo hi : ℕ) (f : FourierCoeff → ℝ) : Prop :=
  ∃ p : Poly Axis, lo ≤ p.order ∧ deg p ≤ hi ∧
    ∀ x : FourierCoeff, p.eval (readAxis x) = f x

def ComplexRep (lo hi : ℕ) (f : FourierCoeff → ℂ) : Prop :=
  RealRep lo hi (fun x => (f x).re) ∧ RealRep lo hi (fun x => (f x).im)

private theorem sum_closed {α β : Type} [AddCommMonoid β]
    (P : (FourierCoeff → β) → Prop) (hz : P (fun _ => 0))
    (ha : ∀ f g, P f → P g → P (fun x => f x + g x))
    (s : Finset α) (f : α → FourierCoeff → β) (hf : ∀ a, P (f a)) :
    P (fun x => ∑ a ∈ s, f a x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using hz
  | @insert a s h ih =>
    simp only [Finset.sum_insert h]
    exact ha (f a) (fun x => ∑ i ∈ s, f i x) (hf a) ih

namespace RealRep
variable {l u m v : ℕ} {f g : FourierCoeff → ℝ}

theorem congr (hf : RealRep l u f) (he : ∀ x, f x = g x) : RealRep l u g :=
  (funext he : f = g) ▸ hf

theorem widen (hf : RealRep l u f) (hl : m ≤ l) (hu : u ≤ v) :
    RealRep m v f := by
  obtain ⟨p, hp, hd, he⟩ := hf
  exact ⟨p, hl.trans hp, hd.trans hu, he⟩

theorem coord (i : Axis) : RealRep 1 1 (fun x => readAxis x i) :=
  ⟨.coord i, le_rfl, le_rfl, fun _ => rfl⟩

theorem add (hf : RealRep l u f) (hg : RealRep l u g) :
    RealRep l u (fun x => f x + g x) := by
  obtain ⟨p, hp, hd, he⟩ := hf
  obtain ⟨q, hq, hk, hj⟩ := hg
  exact ⟨.add p q, le_min hp hq, max_le hd hk, fun x => congrArg₂ (· + ·) (he x) (hj x)⟩

theorem mul (hf : RealRep l u f) (hg : RealRep m v g) :
    RealRep (l + m) (u + v) (fun x => f x * g x) := by
  obtain ⟨p, hp, hd, he⟩ := hf
  obtain ⟨q, hq, hk, hj⟩ := hg
  exact ⟨.mul p q, Nat.add_le_add hp hq, Nat.add_le_add hd hk,
    fun x => congrArg₂ (· * ·) (he x) (hj x)⟩

theorem scale (hf : RealRep l u f) (c : ℝ) : RealRep l u (fun x => c * f x) := by
  obtain ⟨p, hp, hd, he⟩ := hf
  refine ⟨p.scale c, by simpa only [Poly.order_scale] using hp, ?_, ?_⟩
  · change 0 + deg p ≤ u
    rwa [zero_add]
  · intro x
    rw [Poly.eval_scale, he]

theorem sub (hf : RealRep l u f) (hg : RealRep l u g) :
    RealRep l u (fun x => f x - g x) := by
  refine (hf.add (hg.scale (-1))).congr ?_
  intro x
  change f x + (-1) * g x = f x - g x
  rw [neg_one_mul, sub_eq_add_neg]

/-- Preserve the prescribed order even when a Fourier sum is empty. -/
theorem zero (d : ℕ) : RealRep d d (fun _ => 0) := by
  induction d with
  | zero => exact ⟨.scalar 0, le_rfl, le_rfl, fun _ => rfl⟩
  | succ d ih =>
    refine (ih.mul (coord (0, 0, false))).congr ?_
    intro x
    exact zero_mul _

theorem sum {α : Type} (d : ℕ) (s : Finset α) (f : α → FourierCoeff → ℝ)
    (hf : ∀ a, RealRep d d (f a)) : RealRep d d (fun x => ∑ a ∈ s, f a x) :=
  sum_closed (RealRep d d) (zero d) (fun _ _ hp hq => hp.add hq) s f hf

end RealRep

namespace ComplexRep
variable {l u m v : ℕ} {f g : FourierCoeff → ℂ}

theorem coord (k : Frequency) (i : Fin 3) : ComplexRep 1 1 (fun x => x k i) :=
  ⟨RealRep.coord (k, i, false), RealRep.coord (k, i, true)⟩

theorem const (a : ℂ) : ComplexRep 0 0 (fun _ => a) :=
  ⟨⟨.scalar a.re, le_rfl, le_rfl, fun _ => rfl⟩,
   ⟨.scalar a.im, le_rfl, le_rfl, fun _ => rfl⟩⟩

theorem widen (hf : ComplexRep l u f) (hl : m ≤ l) (hu : u ≤ v) :
    ComplexRep m v f :=
  ⟨hf.1.widen hl hu, hf.2.widen hl hu⟩

theorem add (hf : ComplexRep l u f) (hg : ComplexRep l u g) :
    ComplexRep l u (fun x => f x + g x) :=
  ⟨hf.1.add hg.1, hf.2.add hg.2⟩

theorem sub (hf : ComplexRep l u f) (hg : ComplexRep l u g) :
    ComplexRep l u (fun x => f x - g x) :=
  ⟨hf.1.sub hg.1, hf.2.sub hg.2⟩

theorem mul (hf : ComplexRep l u f) (hg : ComplexRep m v g) :
    ComplexRep (l + m) (u + v) (fun x => f x * g x) :=
  ⟨(hf.1.mul hg.1).sub (hf.2.mul hg.2), (hf.1.mul hg.2).add (hf.2.mul hg.1)⟩

theorem mul_const (hf : ComplexRep l u f) (a : ℂ) :
    ComplexRep l u (fun x => f x * a) :=
  hf.mul (const a)

theorem const_mul (hf : ComplexRep l u f) (a : ℂ) :
    ComplexRep l u (fun x => a * f x) := by
  simpa only [zero_add] using (const a).mul hf

theorem div_const (hf : ComplexRep l u f) (a : ℂ) :
    ComplexRep l u (fun x => f x / a) := by
  simpa only [div_eq_mul_inv] using hf.mul_const a⁻¹

theorem normSq (hf : ComplexRep l u f) :
    RealRep (l + l) (u + u) (fun x => Complex.normSq (f x)) :=
  (hf.1.mul hf.1).add (hf.2.mul hf.2)

theorem sum {α : Type} (d : ℕ) (s : Finset α) (f : α → FourierCoeff → ℂ)
    (hf : ∀ a, ComplexRep d d (f a)) : ComplexRep d d (fun x => ∑ a ∈ s, f a x) :=
  sum_closed (ComplexRep d d) ⟨RealRep.zero d, RealRep.zero d⟩
    (fun _ _ hp hq => hp.add hq) s f hf

end ComplexRep

theorem transport (N : ℕ) (k : Frequency) (i : Fin 3) :
    ComplexRep 2 2 (fun x => coefficientTransport N x k i) := by
  let w : Frequency → Fin 3 → ℂ := fun p j =>
    ((2 * Real.pi * ((k j - p j : ℤ) : ℝ) : ℝ) : ℂ) * Complex.I
  refine ComplexRep.sum 2 (cutoffModes N)
    (fun p x => (∑ j : Fin 3, x p j * w p j) * x (k - p) i) ?_
  intro p
  have hlin := ComplexRep.sum 1 (Finset.univ : Finset (Fin 3)) (fun j x => x p j * w p j)
    (fun j => (ComplexRep.coord p j).mul_const (w p j))
  exact hlin.mul (ComplexRep.coord (k - p) i)

theorem projected (N : ℕ) (k : Frequency) (i : Fin 3) :
    ComplexRep 2 2 (fun x => coefficientLeray k (coefficientTransport N x k) i) := by
  by_cases hk : k = 0
  · simp only [coefficientLeray, if_pos hk]
    exact transport N k i
  · simp only [coefficientLeray, if_neg hk]
    have hdot := ComplexRep.sum 2 (Finset.univ : Finset (Fin 3))
      (fun j x => (k j : ℂ) * coefficientTransport N x k j)
      (fun j => (transport N k j).const_mul (k j : ℂ))
    exact (transport N k i).sub
      ((hdot.const_mul (k i : ℂ)).div_const (∑ j : Fin 3, (k j : ℂ) ^ 2))

theorem velocity (ν : ℝ) (N : ℕ) (k : Frequency) (i : Fin 3) :
    ComplexRep 1 2 (fun x => galerkinRhs ν N x k i) := by
  have hlin := (ComplexRep.coord k i).const_mul
    (-((ν * (2 * Real.pi) ^ 2 * (galerkinFreqSq k : ℝ) : ℝ) : ℂ))
  have h12 : (1 : ℕ) ≤ 2 := by decide
  exact (hlin.widen le_rfl h12).sub ((projected N k i).widen h12 le_rfl)

theorem raw_axis (ν : ℝ) (N : ℕ) (i : Axis) :
    ∃ p : Poly Axis, 1 ≤ p.order ∧ deg p ≤ 2 ∧
      ∀ x : FourierCoeff, p.eval (readAxis x) = readAxis (galerkinRhs ν N x) i := by
  have h := velocity ν N i.1 i.2.1
  by_cases hb : i.2.2 = true
  · simp only [readAxis, if_pos hb]
    exact h.2
  · simp only [readAxis, if_neg hb]
    exact h.1

theorem dissipation (N : ℕ) : RealRep 2 2 (fun x => coefficientDissipation N x) := by
  let w : Frequency → ℝ := fun k => (2 * Real.pi) ^ 2 * (galerkinFreqSq k : ℝ)
  refine RealRep.sum 2 (cutoffModes N)
    (fun k x => ∑ i : Fin 3, w k * Complex.normSq (x k i)) ?_
  intro k
  exact RealRep.sum 2 (Finset.univ : Finset (Fin 3)) (fun i x => w k * Complex.normSq (x k i))
    (fun i => (ComplexRep.coord k i).normSq.scale (w k))

theorem rate (ν : ℝ) (n : ℕ) : RealRep 4 4 (fun x => (native ν).rate ν n x) := by
  have hd := dissipation (n + 1)
  refine ((hd.mul hd).scale ((ν ^ 3)⁻¹)).congr ?_
  intro x
  change (ν ^ 3)⁻¹ * (coefficientDissipation (n + 1) x * coefficientDissipation (n + 1) x) =
    coefficientDissipation (n + 1) x ^ 2 / ν ^ 3
  rw [sq, div_eq_mul_inv, mul_comm ((ν ^ 3)⁻¹)]

end FourierEncoding

/-- The native vector field has degree one through two and the rate is quartic.
The mass bound is finite at a fixed cutoff and radius. -/
theorem fourier (ν : ℝ) (n : ℕ) (R : ℝ) :
    ∃ (F : Axis → Poly Axis) (q : Poly Axis) (K : ℝ), 0 < K ∧
      (∀ i, 1 ≤ (F i).order) ∧ (∀ i, deg (F i) ≤ 2) ∧
      (∀ i, mass R (F i) ≤ K) ∧ 4 ≤ q.order ∧
      (∀ x : FourierCoeff, ∀ i, (F i).eval (readAxis x) = fieldAxis ν n x i) ∧
      (∀ x : FourierCoeff, q.eval (readAxis x) = (native ν).rate ν n x) := by
  classical
  choose P hP using FourierEncoding.raw_axis ν (n + 1)
  obtain ⟨q, hq, _, heq⟩ := FourierEncoding.rate ν n
  let F : Axis → Poly Axis := fun i =>
    if i.1 ∈ cutoffModes (n + 1) then P i else (Poly.coord i).scale 0
  let s : Finset Axis :=
    (cutoffModes (n + 1)).product (Finset.univ : Finset (Fin 3 × Bool))
  let M : ℝ := ∑ i ∈ s, |mass R (P i)|
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hK : 0 < M + 1 := add_pos_of_nonneg_of_pos hM one_pos
  refine ⟨F, q, M + 1, hK, ?_, ?_, ?_, hq, ?_, heq⟩
  · intro i
    by_cases h : i.1 ∈ cutoffModes (n + 1)
    · simpa only [F, if_pos h] using (hP i).1
    · simp [F, h, Poly.scale, Poly.order]
  · intro i
    by_cases h : i.1 ∈ cutoffModes (n + 1)
    · simpa only [F, if_pos h] using (hP i).2.1
    · simp [F, h, Poly.scale, deg]
  · intro i
    by_cases h : i.1 ∈ cutoffModes (n + 1)
    · have hi : i ∈ s := Finset.mem_product.mpr ⟨h, Finset.mem_univ _⟩
      have hle : |mass R (P i)| ≤ M :=
        Finset.single_le_sum (f := fun j => |mass R (P j)|) (fun _ _ => abs_nonneg _) hi
      simp only [F, if_pos h]
      exact (le_abs_self _).trans (hle.trans (le_add_of_nonneg_right zero_le_one))
    · simpa [F, h, Poly.scale, mass] using hK.le
  · intro x i
    by_cases h : i.1 ∈ cutoffModes (n + 1)
    · simpa only [F, fieldAxis, if_pos h] using (hP i).2.2 x
    · simp [F, fieldAxis, h]

end T3Liouville.WA
end
