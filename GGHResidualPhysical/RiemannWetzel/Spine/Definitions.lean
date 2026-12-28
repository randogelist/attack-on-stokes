import RiemannWetzel.Spine.Reference

/-! RW00 and its support-restricted versions, stated without a construction witness. -/
noncomputable section
namespace RiemannWetzel
open Filter Set
open scoped Topology
set_option autoImplicit false

def Normalized (f : Fn) : Prop :=
  Tendsto (fun x : ℝ => f (x : ℂ) / xi (x : ℂ)) atTop (𝓝 1)

def Discrepancy (f : Fn) : Prop :=
  ∀ T : ℝ, 0 < T → count f T ≤ count xi T ∧ count xi T ≤ count f T + 1

structure Admissible (f : Fn) : Prop where
  entire : Differentiable ℂ f
  nonzero : f ≠ 0
  order : OrderOne f
  symmetry : RealEven f
  line : OnLine f
  finite : FiniteBands f
  discrepancy : Discrepancy f
  normalized : Normalized f

def RIEMANN_WETZEL_HYPOTHESIS : Prop := Wetzel Admissible

def Confined (U : Set ℝ) (f : Fn) : Prop :=
  Admissible f ∧ ∀ T : ℝ, 0 < T → T ∉ U → count f T = count xi T

def RW (U : Set ℝ) : Prop := Wetzel (Confined U)
def RWjet (U : Set ℝ) : Prop := JetWetzel (Confined U)

def Height (t : ℝ) : Prop := 0 < t ∧ ∃ z : ℂ, xi z = 0 ∧ z.im = t

def J (U : Set ℝ) : Set ℝ :=
  {t | Height t ∧ ∃ u : ℝ, t < u ∧ Ico t u ⊆ U}

def Exact (f : Fn) : Prop :=
  Admissible f ∧ ∀ T : ℝ, 0 < T → count f T = count xi T

theorem rw_univ : RW univ ↔ RIEMANN_WETZEL_HYPOTHESIS := by
  have he : Confined univ = Admissible := by
    funext f
    apply propext
    exact ⟨And.left, fun h => ⟨h, fun T _ hn => (hn (mem_univ T)).elim⟩⟩
  unfold RW RIEMANN_WETZEL_HYPOTHESIS
  rw [he]

/-- Every occurrence has its own index. The last occurrence of a height may move. -/
structure Spectrum where
  g : ℕ → ℝ
  δ : ℕ → ℝ
  positive : ∀ n, 0 < g n
  sorted : Monotone g
  escapes : Tendsto g atTop atTop
  strip : ∀ n, |δ n| ≤ 1 / 2
  summable : Summable (fun n => ((g n)^2)⁻¹)

namespace Spectrum

def a (D : Spectrum) (n : ℕ) : ℝ := (D.g n)^2
def den (D : Spectrum) (n : ℕ) : ℝ := D.a n + (D.δ n)^2
def rho (D : Spectrum) (n : ℕ) : ℂ := half + (D.δ n : ℂ) + (D.g n : ℂ) * Complex.I

theorem a_pos (D : Spectrum) (n : ℕ) : 0 < D.a n := sq_pos_of_pos (D.positive n)
theorem den_pos (D : Spectrum) (n : ℕ) : 0 < D.den n :=
  add_pos_of_pos_of_nonneg (D.a_pos n) (sq_nonneg _)
theorem mono (D : Spectrum) : Monotone D.a := by
  intro i j hij
  exact pow_le_pow_left₀ (D.positive i).le (D.sorted hij) 2

def factor (D : Spectrum) (b : Config) (s : ℂ) (n : ℕ) : ℂ :=
  ((s - half)^2 + (b n : ℂ)) / (D.den n : ℂ)

def curve (D : Spectrum) (b : Config) : Fn :=
  fun s => xi half * ∏' n, D.factor b s n

def ref (D : Spectrum) : Fn := D.curve D.a

/-- Decoupling from U allows the same analytic estimates at b=a. -/
def Box (D : Spectrum) (b : Config) : Prop :=
  ∀ n, D.a n ≤ b n ∧ b n ≤ D.a n + 1 ∧
    (D.a n < b n → b n < D.a (n + 1))

theorem base_box (D : Spectrum) : D.Box D.a :=
  fun _ => ⟨le_rfl, by linarith, fun h => (lt_irrefl _ h).elim⟩

def active (D : Spectrum) (U : Set ℝ) : Set ℕ :=
  {n | D.g n ∈ J U ∧ D.g n < D.g (n+1)}

def canMove (D : Spectrum) (U : Set ℝ) (n : ℕ) (x : ℝ) : Prop := by
  classical
  exact if n ∈ D.active U then
    D.a n < x ∧ x < D.a n + 1 ∧ x < D.a (n+1) ∧
      ∃ y : ℝ, Real.sqrt x < y ∧ Ico (D.g n) y ⊆ U
  else x = D.a n

def allowed (D : Spectrum) (U : Set ℝ) (b : Config) : Prop :=
  ∀ n, D.canMove U n (b n)

/-- An occurrence count up to a known cutoff, with the height test in squared units. -/
def prefixCount (b : Config) (T : ℝ) (k : ℕ) : ℕ := by
  classical
  exact ∑ i ∈ Finset.range k, if b i ≤ T^2 then 1 else 0

def Reads (D : Spectrum) (f : Fn) (b : Config) : Prop :=
  ∀ (T : ℝ) (k : ℕ), 0 < T → T < D.g k → count f T = prefixCount b T k

/-- The bare sequence is never treated as the zeta zero list without this interface. -/
structure Identifies (D : Spectrum) : Prop where
  actual : ∀ n, xi (D.rho n) = 0
  occurs : ∀ z : ℂ, xi z = 0 → 0 < z.im →
    {n | D.rho n = z}.Finite ∧ {n | D.rho n = z}.ncard = analyticOrderNatAt xi z
  heights : ∀ t, Height t ↔ ∃ n, D.g n = t
  counts : D.Reads xi D.a

end Spectrum
end RiemannWetzel
end
