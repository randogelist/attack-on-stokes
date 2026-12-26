import TheEndOfRH.GrandRHGL12.Spine.Families
import TheEndOfRH.LiteratureRH.Descent.DedekindDegreeOne

/-!
Arithmetic realization of the WX03 GL₁ and GL₂ inputs.

Rank one uses continuous unitary idele class characters. Rank two uses
bounded continuous cuspidal adelic Hecke eigenvectors, identified by
central character and almost all Hecke eigenvalues. The carriers and
right-half-plane Euler data are independent of GrandRH. The final adapter
requires the analytic and selected-coverage proofs specified below.

Uncompiled source. The classical comparison with automorphic representations
and the analytic arguments are in the accompanying B-Tier text.
-/

set_option autoImplicit false
noncomputable section

namespace GrandRHGL12.Arithmetic

open Filter NumberField IsDedekindDomain TheEndOfRH TheEndOfRH.RHAxioms
open scoped NumberField NumberField.AdeleRing Topology Classical BigOperators

universe u

abbrev Ideles (K : Type u) [Field K] [NumberField K] := (𝔸[K])ˣ

def principal {K : Type u} [Field K] [NumberField K] (a : Kˣ) : Ideles K :=
  Units.map (algebraMap K 𝔸[K]).toMonoidHom a

abbrev HeckeOne (K : Type u) [Field K] [NumberField K] :=
  {ω : ContinuousMonoidHom (Ideles K) Circle // ∀ a : Kˣ, ω (principal a) = 1}

def trivialHecke (K : Type u) [Field K] [NumberField K] : HeckeOne K :=
  ⟨1, fun _ => rfl⟩

abbrev GL2A (K : Type u) [Field K] [NumberField K] :=
  Matrix.GeneralLinearGroup (Fin 2) 𝔸[K]

abbrev PrimePlace (K : Type u) [Field K] [NumberField K] :=
  HeightOneSpectrum (𝓞 K)

section Local

variable {K : Type u} [Field K] [NumberField K]

def q (v : PrimePlace K) : ℕ := Ideal.absNorm v.asIdeal

def rationalPoint (g : Matrix.GeneralLinearGroup (Fin 2) K) : GL2A K :=
  Matrix.GeneralLinearGroup.map (algebraMap K 𝔸[K]) g

def scalarPoint (z : Ideles K) : GL2A K :=
  Matrix.GeneralLinearGroup.scalar (Fin 2) z

def upper (x : 𝔸[K]) : GL2A K :=
  Matrix.GeneralLinearGroup.upperRightHom x

/-- On the compact additive quotient K∖A, these uniform translated averages
are equivalent to vanishing of the Haar constant term. -/
def VanishingConstantTerm (f : GL2A K → ℂ) : Prop :=
  ∀ (g : GL2A K) (ε : ℝ), 0 < ε →
    ∃ m : ℕ, 0 < m ∧ ∃ t : Fin m → 𝔸[K], ∀ x : 𝔸[K],
      ‖(m : ℂ)⁻¹ * ∑ j : Fin m, f (upper (x + t j) * g)‖ < ε

def OnlyAt (v : PrimePlace K) (g : GL2A K) : Prop :=
  ∀ i j : Fin 2,
    (g.val i j).1 = ((1 : GL2A K).val i j).1 ∧
    ∀ w : PrimePlace K, w ≠ v →
      (g.val i j).2 w = ((1 : GL2A K).val i j).2 w

def IntegralAt (v : PrimePlace K) (g : GL2A K) : Prop :=
  ∀ i j : Fin 2, ‖(g.val i j).2 v‖ ≤ 1

def CompactAt (v : PrimePlace K) (g : GL2A K) : Prop :=
  OnlyAt v g ∧ IntegralAt v g ∧ IntegralAt v g⁻¹

/-- Integral with determinant valuation one, hence the standard Hecke
double coset by the elementary divisors theorem over the local DVR. -/
def HeckeShell (v : PrimePlace K) (g : GL2A K) : Prop :=
  OnlyAt v g ∧ IntegralAt v g ∧
    ‖((Matrix.GeneralLinearGroup.det g).val).2 v‖ = (q v : ℝ)⁻¹

def CosetReps (v : PrimePlace K) (r : Fin (q v + 1) → GL2A K) : Prop :=
  (∀ i, HeckeShell v (r i)) ∧
  ∀ g : GL2A K, HeckeShell v g → ∃! i, CompactAt v ((r i)⁻¹ * g)

def HeckeEigen (v : PrimePlace K) (f : GL2A K → ℂ) (a : ℂ) : Prop :=
  ∀ r : Fin (q v + 1) → GL2A K, CosetReps v r → ∀ g : GL2A K,
    (Real.sqrt (q v : ℝ) : ℂ)⁻¹ * (∑ i, f (g * r i)) = a * f g

end Local

/-- Actual automorphy, central character, cuspidality and spherical
Hecke eigenrelations outside an explicitly finite set. -/
structure CuspEigen (K : Type u) [Field K] [NumberField K] where
  centralChar : HeckeOne K
  f : GL2A K → ℂ
  continuous_f : Continuous f
  nonzero : ∃ g, f g ≠ 0
  bounded : ∃ C : ℝ, ∀ g, ‖f g‖ ≤ C
  automorphic : ∀ (γ : Matrix.GeneralLinearGroup (Fin 2) K) (g : GL2A K),
    f (rationalPoint γ * g) = f g
  central : ∀ z : Ideles K, ∀ g : GL2A K, f (scalarPoint z * g) = (centralChar.val z : ℂ) * f g
  cuspidal : VanishingConstantTerm f
  bad : Finset (PrimePlace K)
  spherical : ∀ v, v ∉ bad → ∀ k, CompactAt v k → ∀ g, f (g * k) = f g
  cosets : ∀ v, v ∉ bad → ∃ r, CosetReps v r
  eigen : ∀ v, v ∉ bad → ∃! a, HeckeEigen v f a

section Eigen

variable {K : Type u} [Field K] [NumberField K]

def eigenvalue (F : CuspEigen K) (v : PrimePlace K) : ℂ :=
  if hv : v ∉ F.bad then (F.eigen v hv).exists.choose else 0

theorem eigenvalue_spec (F : CuspEigen K) (v : PrimePlace K) (hv : v ∉ F.bad) :
    HeckeEigen v F.f (eigenvalue F v) := by
  rw [eigenvalue, dif_pos hv]
  exact (F.eigen v hv).exists.choose_spec

def heckeClass (F : CuspEigen K) : Set (CuspEigen K) :=
  {G | G.centralChar = F.centralChar ∧
    ∀ᶠ v in (Filter.cofinite : Filter (PrimePlace K)), eigenvalue G v = eigenvalue F v}

theorem mem_heckeClass (F : CuspEigen K) : F ∈ heckeClass F :=
  ⟨rfl, Eventually.of_forall (fun _ => rfl)⟩

end Eigen

/-- Only systems realized by actual cusp eigenvectors occur. -/
abbrev CuspTwo (K : Type u) [Field K] [NumberField K] :=
  ↥(Set.range (heckeClass (K := K)))

def representative {K : Type u} [Field K] [NumberField K] (π : CuspTwo K) :
    CuspEigen K := π.property.choose

theorem representative_spec {K : Type u} [Field K] [NumberField K] (π : CuspTwo K) :
    heckeClass (representative π) = π.val := π.property.choose_spec

/-! ## Cyclic even twists and the two independent Euler constructions -/

/-- Squaring a generator gives a generator of the even subgroup
for an odd prime. Only good odd primes and 0 < i < (ℓ-1)/2 are read. -/
def generator (ℓ : ℕ) (hp : ℓ.Prime) :
    {ξ : DirichletCharacter ℂ ℓ // orderOf ξ = ℓ - 1} := by
  letI : Fact ℓ.Prime := ⟨hp⟩
  letI : NeZero ℓ := ⟨hp.ne_zero⟩
  let e := Classical.choice (DirichletCharacter.mulEquiv_units ℂ ℓ)
  let a := (IsCyclic.exists_generator (α := (ZMod ℓ)ˣ)).choose
  have ha : orderOf a = Nat.card (ZMod ℓ)ˣ :=
    orderOf_eq_card_of_forall_mem_zpowers
      (IsCyclic.exists_generator (α := (ZMod ℓ)ˣ)).choose_spec
  refine ⟨e.symm a, ?_⟩
  rw [e.symm.orderOf_eq, ha, Nat.card_eq_fintype_card,
    ZMod.card_units_eq_totient, Nat.totient_prime hp]

def evenTwist (ℓ i : ℕ) : DirichletCharacter ℂ ℓ :=
  if h : ℓ.Prime then (generator ℓ h).val ^ (2 * i) else 1

theorem evenTwist_ne_one {ℓ i : ℕ} (hp : ℓ.Prime)
    (hi : 0 < i) (hi' : i < twistCount ℓ) : evenTwist ℓ i ≠ 1 := by
  rw [evenTwist, dif_pos hp]
  intro he
  have h := orderOf_le_of_pow_eq_one (by omega : 0 < 2 * i) he
  rw [(generator ℓ hp).property] at h
  unfold twistCount at hi'
  omega

def chi (ℓ i n : ℕ) : ℂ := evenTwist ℓ i (n : ZMod ℓ)

structure EulerRow where
  value : ℂ → ℂ
  converges : Prop

structure Profile where
  cutoff : ℕ
  row : ℕ → ℕ → EulerRow

def normCount (K : Type u) [Field K] [NumberField K] (n : ℕ) : ℂ :=
  Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n}

def heckeCoeff (K : Type u) [Field K] [NumberField K] (ℓ i n : ℕ) : ℂ :=
  chi ℓ i n * normCount K n

/-- The GL₁ self-pair is trivial, independently of the unitary Hecke character. -/
def oneProfile (K : Type u) [Field K] [NumberField K] : Profile where
  cutoff := 2 + (NumberField.discr K).natAbs
  row := fun ℓ i =>
    { value := LSeries (heckeCoeff K ℓ i)
      converges := ∀ s : ℂ, 2 < s.re → LSeriesSummable (heckeCoeff K ℓ i) s }

def oneAt {K : Type u} [Field K] [NumberField K] (_ω : HeckeOne K) : Profile :=
  oneProfile K

theorem oneAt_independent {K : Type u} [Field K] [NumberField K] (ω η : HeckeOne K) :
    oneAt ω = oneAt η := rfl

/-- For unitary-normalized a = α+β, b = |a|²-2 is α/β + β/α. -/
def ratioTrace (b : ℝ) : ℕ → ℝ
  | 0 => 2
  | 1 => b
  | r + 2 => b * ratioTrace b (r + 1) - ratioTrace b r

def tensorTrace (a : ℂ) (r : ℕ) : ℝ :=
  2 + ratioTrace (‖a‖ ^ 2 - 2) r

theorem tensorTrace_one (a : ℂ) : tensorTrace a 1 = ‖a‖ ^ 2 := by
  simp only [tensorTrace, ratioTrace]
  ring

theorem ratioTrace_powers (b : ℝ) (x y : ℂ) (h : x + y = (b : ℂ)) (hxy : x * y = 1)
    (r : ℕ) : (ratioTrace b r : ℂ) = x ^ r + y ^ r := by
  induction r using Nat.twoStepInduction with
  | zero => norm_num [ratioTrace]
  | one => simpa [ratioTrace] using h.symm
  | more r ih ih' =>
    rw [ratioTrace, Complex.ofReal_sub, Complex.ofReal_mul, ih', ih, ← h]
    have h₀ : x ^ r * (x * y) = x ^ r := by rw [hxy, mul_one]
    have h₁ : y ^ r * (x * y) = y ^ r := by rw [hxy, mul_one]
    linear_combination h₀ + h₁

section TensorNorm

open scoped ComplexConjugate

/-- For a unitary unramified pair, the determinant has modulus one and
the conjugate trace is the contragredient trace. These two scalar laws
already imply the identity at every power, even for repeated roots. -/
theorem tensorTrace_eq_norm (a b : ℂ) (hdet : ‖a * b‖ = 1)
    (htrace : conj (a + b) = a⁻¹ + b⁻¹) (k : ℕ) :
    tensorTrace (a + b) k = ‖a ^ k + b ^ k‖ ^ 2 := by
  have hab : a * b ≠ 0 := by
    intro h
    rw [h, norm_zero] at hdet
    exact zero_ne_one hdet
  have ha : a ≠ 0 := left_ne_zero_of_mul hab
  have hb : b ≠ 0 := right_ne_zero_of_mul hab
  have hprod : conj a * conj b = a⁻¹ * b⁻¹ := by
    rw [← map_mul, ← mul_inv]
    apply mul_left_cancel₀ hab
    rw [mul_inv_cancel₀ hab, Complex.mul_conj, ← Complex.sq_norm,
      hdet, one_pow, Complex.ofReal_one]
  rw [map_add] at htrace
  have hroot : (conj a - a⁻¹) * (conj a - b⁻¹) = 0 := by
    linear_combination (conj a) * htrace - hprod
  have hdual (r : ℕ) : conj (a ^ r + b ^ r) = (a⁻¹) ^ r + (b⁻¹) ^ r := by
    rw [map_add, map_pow, map_pow]
    rcases mul_eq_zero.mp hroot with h | h
    · have hx := sub_eq_zero.mp h
      rw [hx] at htrace
      rw [hx, add_left_cancel htrace]
    · have hx := sub_eq_zero.mp h
      rw [hx, add_comm (a⁻¹) (b⁻¹)] at htrace
      rw [hx, add_left_cancel htrace, add_comm]
  have hnorm (r : ℕ) :
      ((‖a ^ r + b ^ r‖ ^ 2 : ℝ) : ℂ) =
        2 + ((a * b⁻¹) ^ r + (b * a⁻¹) ^ r) := by
    rw [Complex.sq_norm, ← Complex.mul_conj, hdual]
    calc
      _ = (a * a⁻¹) ^ r + (b * b⁻¹) ^ r +
          ((a * b⁻¹) ^ r + (b * a⁻¹) ^ r) := by
            simp only [mul_pow]
            ring
      _ = _ := by
        rw [mul_inv_cancel₀ ha, mul_inv_cancel₀ hb, one_pow]
        ring
  have hsum : a * b⁻¹ + b * a⁻¹ = ((‖a + b‖ ^ 2 - 2 : ℝ) : ℂ) := by
    have h₁ := hnorm 1
    simp only [pow_one] at h₁
    rw [Complex.ofReal_sub, Complex.ofReal_ofNat, h₁]
    ring
  have hxy : (a * b⁻¹) * (b * a⁻¹) = 1 := by
    calc
      _ = (a * a⁻¹) * (b * b⁻¹) := by ring
      _ = 1 := by rw [mul_inv_cancel₀ ha, mul_inv_cancel₀ hb, one_mul]
  apply Complex.ofReal_injective
  rw [tensorTrace, Complex.ofReal_add, Complex.ofReal_ofNat,
    ratioTrace_powers _ _ _ hsum hxy k]
  exact (hnorm k).symm

end TensorNorm

section RankTwoSeries

variable {K : Type u} [Field K] [NumberField K]

/-- Joint logarithm indexed by every retained prime ideal and positive power.
A single twist multiplies the tensor coefficient. -/
def logTerm (F : CuspEigen K) (ℓ i : ℕ) (s : ℂ) (p : PrimePlace K × ℕ) : ℂ :=
  let v := p.1
  let r := p.2 + 1
  if v ∈ F.bad then 0 else
    (tensorTrace (eigenvalue F v) r : ℂ) * (chi ℓ i (q v)) ^ r *
      (q v : ℂ) ^ (-(r : ℂ) * s) / (r : ℂ)

def twoProfile (π : CuspTwo K) : Profile :=
  let F := representative π
  { cutoff := 2 + (NumberField.discr K).natAbs + ∑ v ∈ F.bad, q v
    row := fun ℓ i =>
      { value := fun s => Complex.exp (∑' p, logTerm F ℓ i s p)
        converges := ∀ s : ℂ, 2 < s.re → Summable (logTerm F ℓ i s) } }

end RankTwoSeries

/-! ## Recover the completed divisor from an incomplete Euler germ.

At these two ranks every removed finite or archimedean local pole lies
strictly to the left of Re s = 1/2. Reflecting the left half, while
retaining its original signed coordinate, recovers the completed zeros.
The arithmetic reason for this rule is given in the B-Tier text.
-/

def ExtendsRow (P : EulerRow) (F : ℂ → ℂ) : Prop :=
  AnalyticOnNhd ℂ F Set.univ ∧ (∀ s : ℂ, 2 < s.re → F s = P.value s)

/-- For degree one, identify the actual analytic continuation directly with
Mathlib's Dirichlet L-function using the project's ideal-count theorem. -/
theorem degreeOne_coeff {K : Type} [Field K] [NumberField K]
    (hd : Module.finrank ℚ K = 1) (ℓ i : ℕ) :
    heckeCoeff K ℓ i = fun n : ℕ => evenTwist ℓ i (n : ZMod ℓ) := by
  funext n
  have hc := TheEndOfRH.LiteratureRH.Descent.DedekindDegreeOne.coefficient hd n
  simp [heckeCoeff, normCount, chi, hc]

theorem degreeOne_analytic {K : Type} [Field K] [NumberField K]
    (hd : Module.finrank ℚ K = 1) {ℓ i : ℕ} [NeZero ℓ] (hp : ℓ.Prime)
    (hi : 0 < i) (hi' : i < twistCount ℓ) :
    ((oneProfile K).row ℓ i).converges ∧
    ExtendsRow ((oneProfile K).row ℓ i) (DirichletCharacter.LFunction (evenTwist ℓ i)) ∧
    DirichletCharacter.LFunction (evenTwist ℓ i) 3 ≠ 0 := by
  have hχ := evenTwist_ne_one hp hi hi'
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · intro s hs
    change LSeriesSummable (heckeCoeff K ℓ i) s
    rw [degreeOne_coeff hd]
    exact DirichletCharacter.LSeriesSummable_of_one_lt_re _ (by linarith)
  · exact fun z _ => (DirichletCharacter.differentiable_LFunction hχ).analyticAt z
  · intro s hs
    change DirichletCharacter.LFunction (evenTwist ℓ i) s = LSeries (heckeCoeff K ℓ i) s
    rw [degreeOne_coeff hd]
    exact DirichletCharacter.LFunction_eq_LSeries _ (by linarith)
  · have hs : (1 : ℝ) < (3 : ℂ).re := by norm_num
    rw [DirichletCharacter.LFunction_eq_LSeries _ hs]
    exact DirichletCharacter.LSeries_ne_zero_of_one_lt_re _ hs

theorem extension_unique {P : EulerRow} {F G : ℂ → ℂ}
    (hF : ExtendsRow P F) (hG : ExtendsRow P G) : F = G := by
  apply hF.1.eq_of_eventuallyEq hG.1 (z₀ := (3 : ℂ))
  have h : ∀ᶠ s : ℂ in 𝓝 (3 : ℂ), 2 < s.re :=
    (Complex.continuous_re.tendsto (3 : ℂ)).eventually
      (Ioi_mem_nhds (by norm_num : (2 : ℝ) < (3 : ℂ).re))
  filter_upwards [h] with s hs
  exact (hF.2 s hs).trans (hG.2 s hs).symm

def rightPoint (ρ : ℂ) : ℂ :=
  if (1 : ℝ) / 2 ≤ ρ.re then ρ else 1 - star ρ

theorem rightPoint_re (ρ : ℂ) : (1 : ℝ) / 2 ≤ (rightPoint ρ).re := by
  unfold rightPoint
  split_ifs with h
  · exact h
  · simp only [Complex.star_def, Complex.sub_re, Complex.one_re, Complex.conj_re]
    linarith

/-- Distinguish each occurrence by a natural index below its analytic order.
Both sides of the line are retained, and points on the line occur only once
per multiplicity. There is no supplied list of complex numbers. -/
def Occurs (P : EulerRow) (p : ℂ × ℕ) : Prop :=
  ∃ F : ℂ → ℂ, ExtendsRow P F ∧ F (rightPoint p.1) = 0 ∧
    p.2 < analyticOrderNatAt F (rightPoint p.1)

abbrev Occurrence (P : EulerRow) := {p : ℂ × ℕ // Occurs P p}

def point {P : EulerRow} (z : Occurrence P) : ℂ := z.val.1

theorem occurs_iff {P : EulerRow} {F : ℂ → ℂ} (h : ExtendsRow P F) (p : ℂ × ℕ) :
    Occurs P p ↔ F (rightPoint p.1) = 0 ∧ p.2 < analyticOrderNatAt F (rightPoint p.1) := by
  constructor
  · rintro ⟨G, hG, hz, hm⟩
    rw [extension_unique hG h] at hz hm
    exact ⟨hz, hm⟩
  · exact fun hp => ⟨F, h, hp⟩

def Active (A : Profile) (ℓ i : ℕ) : Prop :=
  ℓ.Prime ∧ A.cutoff < ℓ ∧ 0 < i ∧ i < twistCount ℓ

/-- F = Λ times the product of the reciprocals of the removed factors.
Only nonvanishing on the closed right half is needed. The last two hypotheses
are the zero and order consequences of the functional equation of Λ. -/
theorem occurs_completed {P : EulerRow} {Λ U : ℂ → ℂ}
    (hF : ExtendsRow P (Λ * U))
    (hΛ : AnalyticOnNhd ℂ Λ Set.univ) (hU : AnalyticOnNhd ℂ U Set.univ)
    (hu : ∀ s : ℂ, (1 : ℝ) / 2 ≤ s.re → U s ≠ 0)
    (hz : ∀ ρ, Λ (rightPoint ρ) = 0 ↔ Λ ρ = 0)
    (hm : ∀ ρ, analyticOrderNatAt Λ (rightPoint ρ) = analyticOrderNatAt Λ ρ)
    (p : ℂ × ℕ) :
    Occurs P p ↔ Λ p.1 = 0 ∧ p.2 < analyticOrderNatAt Λ p.1 := by
  let z := rightPoint p.1
  have hne : U z ≠ 0 := hu _ (rightPoint_re p.1)
  have ha : AnalyticAt ℂ Λ z := hΛ z (Set.mem_univ _)
  have hb : AnalyticAt ℂ U z := hU z (Set.mem_univ _)
  have ho : analyticOrderNatAt (Λ * U) z = analyticOrderNatAt Λ p.1 := by
    refine Eq.trans ?_ (hm p.1)
    unfold analyticOrderNatAt
    rw [analyticOrderAt_mul ha hb, hb.analyticOrderAt_eq_zero.mpr hne, add_zero]
  rw [occurs_iff hF p, ho, Pi.mul_apply, mul_eq_zero]
  simp only [hu _ (rightPoint_re p.1), or_false, hz]

/-- Purely analytic facts about the specified series and its divisor.
This includes no zero-line assertion or free automorphic or coefficient field. -/
structure AnalyticSupply (A : Profile) : Prop where
  series : ∀ ℓ i, Active A ℓ i → (A.row ℓ i).converges
  continuation : ∀ ℓ i, Active A ℓ i → ∃ F, ExtendsRow (A.row ℓ i) F ∧ F 3 ≠ 0
  countably_infinite : ∀ ℓ i, Active A ℓ i → Nonempty (ℕ ≃ Occurrence (A.row ℓ i))
  decay : ∀ ℓ i, Active A ℓ i → ∀ W : Window, ∀ X : ℝ, 4 < X →
    Summable (fun z : Occurrence (A.row ℓ i) => zeroTerm W X (point z))

/-- The selected project family must cover these particular occurrences. -/
def SelectedCover (A : Profile) : Prop :=
  ∀ ℓ i, Active A ℓ i → ∀ z : Occurrence (A.row ℓ i),
    ∃ L : selectedFamilies.grand.Datum,
      selectedFamilies.grand.nontrivialZero L (point z)

/-- A literal project zero family per fixed arithmetic profile. The labels
are only the good twist indices, so they live in Type even for large K. -/
def marked (A : Profile) : LanglandsAssembly.UniversalCompletedLFamily where
  Object := {p : ℕ × ℕ // Active A p.1 p.2}
  nontrivialZero := fun p ρ => ∃ j, Occurs (A.row p.val.1 p.val.2) (ρ, j)

theorem selectedCover_iff (A : Profile) :
    SelectedCover A ↔ ZeroCover (marked A) (grandMarked selectedFamilies.grand) := by
  constructor
  · intro h p ρ hz
    obtain ⟨j, hj⟩ := hz
    exact h p.val.1 p.val.2 p.property ⟨(ρ, j), hj⟩
  · intro h ℓ i a z
    exact h ⟨(ℓ, i), a⟩ z.val.1 ⟨z.val.2, z.property⟩

/-- Reuse the project's general Hecke-to-Grand obligation if available.
The norm-twist match into the selected Hecke family is still required. -/
theorem one_cover_via_hecke (K : Type u) [Field K] [NumberField K]
    (hmatch : ZeroCover (marked (oneProfile K)) selectedFamilies.hecke.marked)
    (hbridge : ZeroCover selectedFamilies.hecke.marked (grandMarked selectedFamilies.grand)) :
    SelectedCover (oneProfile K) :=
  (selectedCover_iff _).mpr (ZeroCover.trans hmatch hbridge)

theorem marked_RH {A : Profile} (hc : SelectedCover A)
    (hg : GRAND_RH selectedFamilies.grand) : UNIVERSAL_RH (marked A) :=
  restrictRH ((selectedCover_iff A).mp hc) hg

structure Ready (A : Profile) : Prop where
  analytic : AnalyticSupply A
  cover : SelectedCover A

def enumerate {A : Profile} (h : AnalyticSupply A) {ℓ i : ℕ} (a : Active A ℓ i) :
    ℕ ≃ Occurrence (A.row ℓ i) :=
  Classical.choice (h.countably_infinite ℓ i a)

theorem selected_nonempty {A : Profile} (h : Ready A) {ℓ i : ℕ} (a : Active A ℓ i) :
    Nonempty selectedFamilies.grand.Datum := by
  obtain ⟨L, _⟩ := h.cover ℓ i a (enumerate h.analytic a 0)
  exact ⟨L⟩

/-- Inactive positions, including principal twists, are never summed. -/
def entry {A : Profile} (h : AnalyticSupply A) (ℓ i j : ℕ) : ℂ :=
  if a : Active A ℓ i then point (enumerate h a j) else 0

theorem entry_eq {A : Profile} (h : AnalyticSupply A) {ℓ i : ℕ}
    (a : Active A ℓ i) (j : ℕ) :
    entry h ℓ i j = point (enumerate h a j) := by
  rw [entry, dif_pos a]

def toTwistZeros {A : Profile} (h : Ready A) : TwistZeros where
  cutoff := A.cutoff
  zero := entry h.analytic
  covered := by
    intro ℓ hp hl i hi hi' j
    have a : Active A ℓ i := ⟨hp, hl, hi, hi'⟩
    rw [entry_eq h.analytic a]
    exact h.cover ℓ i a (enumerate h.analytic a j)
  converges := by
    intro W X hX ℓ hp hl i hi hi'
    have a : Active A ℓ i := ⟨hp, hl, hi, hi'⟩
    simp only [entry_eq h.analytic a]
    exact (h.analytic.decay ℓ i a W X hX).comp_injective (enumerate h.analytic a).injective

/-- The output agrees with the intrinsic sum, independent of the enumeration. -/
theorem Z_eq_occurrences {A : Profile} (h : Ready A) (W : Window) (X : ℝ)
    {ℓ i : ℕ} (a : Active A ℓ i) :
    Z (toTwistZeros h) W X ℓ i =
      ∑' z : Occurrence (A.row ℓ i), zeroTerm W X (point z) := by
  have hi : i ≠ 0 := Nat.ne_of_gt a.2.2.1
  simp only [Z, if_neg hi, toTwistZeros, entry_eq h.analytic a]
  exact (enumerate h.analytic a).tsum_eq
    (fun z : Occurrence (A.row ℓ i) => zeroTerm W X (point z))

theorem covered_line {A : Profile} (h : SelectedCover A)
    (hg : GRAND_RH selectedFamilies.grand) {ℓ i : ℕ} (a : Active A ℓ i)
    (z : Occurrence (A.row ℓ i)) : (point z).re = (1 : ℝ) / 2 := by
  obtain ⟨L, hz⟩ := h ℓ i a z
  exact hg L _ hz

/-! ## Exact adapters to the original two endpoints -/

/-- The shared rank-indexed carrier is empty outside the requested ranks. -/
def Rep (K : Type u) [Field K] [NumberField K] : ℕ → Type u
  | 1 => HeckeOne K
  | 2 => CuspTwo K
  | _ => ↥(∅ : Set K)

/-- No continuation, zero list, zero cover or conjecture enters the two
arithmetic families. These maps are defined even before a receiver exists. -/
structure ArithmeticFamily (n : ℕ) where
  profile : ∀ (K : Type u) [Field K] [NumberField K], Rep K n → Profile

def gl1Arithmetic : ArithmeticFamily.{u} 1 where
  profile := fun K _ _ _ => oneProfile K

def gl2Arithmetic : ArithmeticFamily.{u} 2 where
  profile := fun _ _ _ π => twoProfile π

def OneInputs : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K], Ready (oneProfile K)

def TwoInputs : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] (π : CuspTwo K), Ready (twoProfile π)

def gl1Family (h : OneInputs.{u}) : Family.{u,u} 1 where
  Rep := Rep
  twists := fun K _ _ _ => toTwistZeros (h K)

def gl2Family (h : TwoInputs.{u}) : Family.{u,u} 2 where
  Rep := Rep
  twists := fun K _ _ π => toTwistZeros (h K π)

/-- Rank one needs only one twist family per number field. -/
theorem gl1_reduction (h : OneInputs.{u}) :
    FirstCorrelation (gl1Family h) ↔
      ∀ (K : Type u) [Field K] [NumberField K], LogFourth (toTwistZeros (h K)) := by
  constructor
  · intro hcorr K _ _
    exact hcorr K (trivialHecke K)
  · intro hcorr K _ _ _
    exact hcorr K

theorem gl2_reduction (h : TwoInputs.{u}) :
    FirstCorrelation (gl2Family h) ↔
      ∀ (K : Type u) [Field K] [NumberField K] (π : CuspTwo K),
        LogFourth (toTwistZeros (h K π)) := by
  rfl

/-- Target propositions. Neither analytic existence nor selected-family
coverage is assumed globally. -/
abbrev GL1_Arithmetic_P0 (h : OneInputs.{u}) : Prop :=
  GL1_P0 (gl1Family h)

abbrev GL2_Arithmetic_P0 (h : TwoInputs.{u}) : Prop :=
  GL2_P0 (gl2Family h)

end GrandRHGL12.Arithmetic
end
