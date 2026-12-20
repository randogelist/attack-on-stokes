import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHGrandDirect.Spine.Arithmetic
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXHeckeSamples
import Mathlib.Data.Nat.Factorization.Induction

/-!
Derive strip identities from arithmetic rows fixed before sampling. The
continuations need only share a connected open region containing the
strip and 2. They may take different values outside that region.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.GrandDirect

open Filter LanglandsAssembly TheEndOfRH GrandReadout
open LanglandsAssembly.GrandRHArithmeticSkeleton
open scoped Topology

/-- Local coefficients of a reciprocal polynomial. The entry c i
is the negative coefficient of X^(i+1) in the denominator. -/
def LocalRecurrence (a : ℕ → ℂ) (p d : ℕ) (c : ℕ → ℂ) : Prop :=
  ∀ n : ℕ, a (p ^ (n + 1)) =
    ∑ i ∈ Finset.range (min d (n + 1)), c i * a (p ^ (n - i))

def CommonEulerFactors (a b : ℕ → ℂ) : Prop :=
  a 1 = 1 ∧ b 1 = 1 ∧
  (∀ x y : ℕ, Nat.Coprime x y → a (x * y) = a x * a y) ∧
  (∀ x y : ℕ, Nat.Coprime x y → b (x * y) = b x * b y) ∧
  ∀ p : ℕ, p.Prime → ∃ (d : ℕ) (c : ℕ → ℂ),
    LocalRecurrence a p d c ∧ LocalRecurrence b p d c

theorem CommonEulerFactors.coeff {a b : ℕ → ℂ} (h : CommonEulerFactors a b) :
    ∀ n : ℕ, n ≠ 0 → a n = b n := by
  obtain ⟨ha, hb, ma, mb, localData⟩ := h
  have powers (p : ℕ) (hp : p.Prime) (k : ℕ) : a (p ^ k) = b (p ^ k) := by
    obtain ⟨d, c, ra, rb⟩ := localData p hp
    induction k using Nat.strongRecOn with
    | ind k ih =>
      cases k with
      | zero => simp [ha, hb]
      | succ k =>
        rw [ra k, rb k]
        apply Finset.sum_congr rfl
        intro i _
        rw [ih (k - i) (Nat.lt_succ_of_le (Nat.sub_le k i))]
  apply Nat.recOnPosPrimePosCoprime
  · intro p k hp _ _
    exact powers p hp k
  · intro hn
    exact (hn rfl).elim
  · intro _
    exact ha.trans hb.symm
  · intro x y _ _ hxy hx hy hn
    rw [ma x y hxy, mb x y hxy, hx (left_ne_zero_of_mul hn), hy (right_ne_zero_of_mul hn)]

theorem CommonEulerFactors.samples {a b : ℕ → ℂ} (h : CommonEulerFactors a b)
    {s : ℂ} (ha : LSeriesSummable a s) (hb : LSeriesSummable b s) :
    WX01.FiniteSample.Passes (a - b) :=
  (WX01.FiniteSample.passes_iff (ha.sub hb)).mpr
    (fun n hn => sub_eq_zero.mpr (h.coeff n hn))

/-- The arithmetic test uses only the first N positive coefficients at N.
Continuation functions are separate from the chosen strip representatives. -/
def RowTest (f g : ℂ → ℂ) : Prop :=
  ∃ (a b : ℕ → ℂ) (F G : ℂ → ℂ) (D : Set ℂ),
    IsOpen D ∧ IsPreconnected D ∧ (2 : ℂ) ∈ D ∧
    (∀ s, InCriticalStrip s → s ∈ D ∧ f s = F s ∧ g s = G s) ∧
    DifferentiableOn ℂ F D ∧ DifferentiableOn ℂ G D ∧
    (∀ s : ℂ, 1 < s.re → LSeriesHasSum a s (F s)) ∧
    (∀ s : ℂ, 1 < s.re → LSeriesHasSum b s (G s)) ∧
    WX01.FiniteSample.Passes (a - b)

theorem row_of_euler {a b : ℕ → ℂ} {f g F G : ℂ → ℂ} {D : Set ℂ}
    (h : CommonEulerFactors a b) (ho : IsOpen D) (hc : IsPreconnected D)
    (h2 : (2 : ℂ) ∈ D)
    (strip : ∀ s, InCriticalStrip s → s ∈ D ∧ f s = F s ∧ g s = G s)
    (hf : DifferentiableOn ℂ F D) (hg : DifferentiableOn ℂ G D)
    (ha : ∀ s : ℂ, 1 < s.re → LSeriesHasSum a s (F s))
    (hb : ∀ s : ℂ, 1 < s.re → LSeriesHasSum b s (G s)) : RowTest f g := by
  have two : 1 < (2 : ℂ).re := by norm_num
  exact ⟨a, b, F, G, D, ho, hc, h2, strip, hf, hg, ha, hb,
    h.samples (ha 2 two).LSeriesSummable (hb 2 two).LSeriesSummable⟩

theorem RowTest.eq {f g : ℂ → ℂ} (h : RowTest f g) :
    ∀ s, InCriticalStrip s → f s = g s := by
  obtain ⟨a, b, F, G, D, ho, hc, h2, strip, hf, hg, ha, hb, test⟩ := h
  have two : 1 < (2 : ℂ).re := by norm_num
  have summ := (ha 2 two).LSeriesSummable.sub (hb 2 two).LSeriesSummable
  have vanish := (WX01.FiniteSample.passes_iff summ).mp test
  have coeff : ∀ {n : ℕ}, n ≠ 0 → a n = b n :=
    fun {n} hn => sub_eq_zero.mp (vanish n hn)
  have he : F =ᶠ[𝓝 (2 : ℂ)] G := by
    have right : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have mem : (2 : ℂ) ∈ {z : ℂ | 1 < z.re} := two
    filter_upwards [right.mem_nhds mem] with z hz
    exact (ha z hz).LSeries_eq.symm.trans ((LSeries_congr coeff z).trans (hb z hz).LSeries_eq)
  have same := (hf.analyticOnNhd ho).eqOn_of_preconnected_of_eventuallyEq
    (hg.analyticOnNhd ho) hc h2 he
  intro s hs
  obtain ⟨mem, left, right⟩ := strip s hs
  exact left.trans ((same mem).trans right.symm)

variable {U : AutomorphicUniverse} {H M : StripLFamily} {G : LanglandsFamily}

/-- The right-hand row may already incorporate the finite Euler deletions. -/
def DegreeOneRows (H : StripLFamily) (U : AutomorphicUniverse) : Prop :=
  ∀ L : H.Object, ∃ (k : U.NumberField) (π : U.Cuspidal k 1) (g : ℂ → ℂ),
    WX01.OmitsFactors g (U.standardL k 1 π) ∧ RowTest (H.value L) g

theorem gl1_of_rows (h : DegreeOneRows H U) : O04.GL1Model H U := by
  intro L
  obtain ⟨k, π, g, omits, rows⟩ := h L
  obtain ⟨T, q, α, loc, eqn⟩ := omits
  exact ⟨k, π, T, q, α, loc, fun s hs => (rows.eq s hs).trans (eqn s hs)⟩

/-- Compare a field with a product containing the chosen finite-order
factor. The cofactor does not have to be nonzero at its zeros. -/
def ClassRows (H : StripLFamily) : Prop :=
  ∀ L : H.Object, ∃ (d : LiteralDedekindValue) (q : ℂ → ℂ),
    RowTest d.val (fun s => q s * H.value L s)

theorem fixed_of_rows (h : ClassRows H) : WX03.FixedCover H := by
  intro L
  obtain ⟨d, q, rows⟩ := h L
  refine ⟨d, ?_⟩
  intro s hs hz
  refine (rows.eq s hs).trans ?_
  change q s * H.value L s = 0
  rw [hz, mul_zero]

def MotivicRows (H M : StripLFamily) : Prop :=
  ∀ L : H.Object, ∃ m : M.Object, RowTest (M.value m) (H.value L)

theorem identify_of_rows (h : MotivicRows H M) : O04.Identifies H M := by
  intro L
  obtain ⟨m, rows⟩ := h L
  exact ⟨m, rows.eq⟩

/-- A raw marked predicate needs a value reading. The candidates are
fixed before any coefficient prefix or point of evaluation is chosen. -/
def GrandRows (G : LanglandsFamily) (U : AutomorphicUniverse) : Prop :=
  ∀ g, ¬ Nonempty (CharacterPresentation (G.nontrivialZero g)) →
    ∃ (v : ℂ → ℂ) (K : U.NumberField) (r : ℕ) (n : Fin r → ℕ)
      (π : ∀ i, U.Cuspidal K (n i)),
      (∀ i, 0 < n i) ∧
      (∀ s, G.nontrivialZero g s ↔ InCriticalStrip s ∧ v s = 0) ∧
      RowTest v (fun s => ∏ i : Fin r, U.standardL K (n i) (π i) s)

theorem grand_of_rows (p : GrandRows G U) : GrandMatch G U := by
  intro g h
  obtain ⟨v, K, r, n, π, pos, marks, rows⟩ := p g h
  refine ⟨K, r, n, π, pos, ?_⟩
  intro s
  rw [marks s]
  apply and_congr_right
  intro hs
  exact iff_of_eq (congrArg (fun z : ℂ => z = 0) (rows.eq s hs))

theorem realization_of_rows {F : RHFamilyData}
    (fields : EulerFields U) (grand : GrandRows F.grand U)
    (hecke : DegreeOneRows (R03.remainder F.hecke) U)
    (finite : ClassRows (R03.remainder F.finiteHecke)) :
    Realization F U :=
  ⟨fields_of_values (values_of_euler fields), grand_of_rows grand,
   gl1_of_rows hecke, Or.inr (fixed_of_rows finite)⟩

#print axioms CommonEulerFactors.coeff
#print axioms CommonEulerFactors.samples
#print axioms row_of_euler
#print axioms RowTest.eq
#print axioms gl1_of_rows
#print axioms fixed_of_rows
#print axioms identify_of_rows
#print axioms grand_of_rows
#print axioms realization_of_rows

end Secondgen.Admission.OddURH.GrandDirect

end
