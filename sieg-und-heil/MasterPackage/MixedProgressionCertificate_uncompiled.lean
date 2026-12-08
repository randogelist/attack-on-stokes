import MasterPackage.MixedPrimeCompositePatterns_uncompiled
import MasterPackage.AffineRelativeWindowEdges_uncompiled

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace MasterPackage.MixedProgressionCertificate

open ChallengerDefinitions ArithmeticSpecialisations
open AffineProgressionThickening AffineLocalDichotomy
open MixedPrimeCompositePatterns
open CofinalPositiveCorrelation AffineRelativeWindowEdges

/-!
SOURCE ONLY — UNCOMPILED.
Before invoking Dickson or a correlation conjecture, construct one fixed
progression on which ALL forbidden forms are eventually composite while
the desired forms retain local eligibility. This makes the mixed-pattern
construction a separate arithmetic certificate.
Then a positive cofinal correlation for every eligible affine system yields
quantitative mixed-pattern abundance on that one fixed progression.
-/

theorem progressionForm_comp (L : AffineForm) (p r q s : ℕ) :
    progressionForm (progressionForm L p r) q s =
      progressionForm L (p*q) (p*s+r) := by
  cases L with
  | mk a b =>
    change (⟨a*p*q,(a*p)*s+(a*r+b)⟩ : AffineForm) =
      ⟨a*(p*q),a*(p*s+r)+b⟩
    congr 1 <;> ring

theorem progressionSystem_comp (S : FiniteAffineSystem) (p r q s : ℕ) :
    progressionSystem (progressionSystem S p r) q s =
      progressionSystem S (p*q) (p*s+r) := by
  classical
  cases S with
  | mk F =>
    simp only [progressionSystem, Finset.image_image, Function.comp_def,
      progressionForm_comp]

/-- A certificate uses a single positive modulus q and a reduced residue r.
The cutoff B only excludes possible values equal to auxiliary prime divisors. -/
def MixedProgressionReady (S : FiniteAffineSystem) (F : List AffineForm)
    (q r B : ℕ) : Prop :=
  0 < q ∧ r < q ∧ (progressionSystem S q r).Eligible ∧
    ∀ n : ℕ, B ≤ n → ∀ K ∈ F, ¬ (K.eval (q*n+r)).Prime

/-- The arithmetic certificate construction uses only eligibility, separation
and the infinitude of ordinary primes. No prime-pattern conjecture is used. -/
theorem MIXED_PROGRESSION_CERTIFICATE_EXISTS
    (S : FiniteAffineSystem) (hS : S.Eligible)
    (F : List AffineForm) (hSlopes : ∀ K ∈ F, 0 < K.slope)
    (hSep : ∀ K ∈ F, SeparatedFrom S K) :
    ∃ q r B : ℕ, MixedProgressionReady S F q r B := by
  classical
  have aux : ∀ k : ℕ, ∀ (T : FiniteAffineSystem) (G : List AffineForm),
      G.length = k → T.Eligible →
      (∀ K ∈ G, 0 < K.slope) → (∀ K ∈ G, SeparatedFrom T K) →
      ∃ q r B : ℕ, MixedProgressionReady T G q r B := by
    intro k
    induction k with
    | zero =>
      intro T G hLen he _ _
      have hG : G = [] := List.length_eq_zero.mp hLen
      subst G
      refine ⟨1,0,0,by decide,by decide,?_,?_⟩
      · have hc : CompatibleProgression T 1 0 := by
          intro p hp hpd L hL
          have hle := Nat.le_of_dvd (by decide : 0 < (1 : ℕ)) hpd
          have h2 := hp.two_le
          omega
        exact PROGRESSION_SYSTEM_ELIGIBLE T he 1 0 (by decide) hc
      · simp
    | succ k ih =>
      intro T G hLen he hSl hSe
      cases G with
      | nil => simp at hLen
      | cons K G =>
        have hLenG : G.length = k := by simpa using hLen
        have hK := hSl K (by simp)
        obtain ⟨p,r,_,hp,hr,hz,hc⟩ :=
          AUXILIARY_PRIME_SEPARATES_FORBIDDEN_FORM T K hK (hSe K (by simp)) 0
        let T' := progressionSystem T p r
        let G' := G.map (fun L => progressionForm L p r)
        have hT' : T'.Eligible := PROGRESSION_SYSTEM_ELIGIBLE T he p r hp.pos hc
        have hLen' : G'.length = k := by simpa [G'] using hLenG
        have hSl' : ∀ L ∈ G', 0 < L.slope := by
          intro L hL
          obtain ⟨J,hJ,rfl⟩ := List.mem_map.mp hL
          exact Nat.mul_pos (hSl J (by simp [hJ])) hp.pos
        have hSe' : ∀ L ∈ G', SeparatedFrom T' L := by
          intro L hL
          obtain ⟨J,hJ,rfl⟩ := List.mem_map.mp hL
          exact separated_progressionForm T J p r hp.pos (hSe J (by simp [hJ]))
        obtain ⟨q,s,B,hq,hs,hEligible,hNo⟩ := ih T' G' hLen' hT' hSl' hSe'
        refine ⟨p*q,p*s+r,max B (p+1),Nat.mul_pos hp.pos hq,?_,?_,?_⟩
        · calc
            p*s+r < p*s+p := Nat.add_lt_add_left hr _
            _ = p*(s+1) := by ring
            _ ≤ p*q := Nat.mul_le_mul_left p (by omega)
        · rw [← progressionSystem_comp]
          exact hEligible
        · intro n hn L hL
          have heval : (p*q)*n+(p*s+r) = p*(q*n+s)+r := by ring
          rw [heval]
          rcases List.mem_cons.mp hL with heq | hm
          · subst L
            have hnB : p+1 ≤ n := (le_max_right _ _).trans hn
            have h₁ := start_le_progression q s n hq
            have h₂ := start_le_progression p r (q*n+s) hp.pos
            have hlt : p < p*(q*n+s)+r := by omega
            exact Nat.not_prime_of_dvd_of_lt
              (divisor_persists_on_progression K p r (q*n+s) hz)
              hp.two_le (hlt.trans_le (affine_eval_ge_start K hK _))
          · have hh := hNo n ((le_max_left _ _).trans hn)
              (progressionForm L p r) (List.mem_map.mpr ⟨L,hm,rfl⟩)
            simpa only [progressionForm_eval] using hh
  exact aux F.length S F rfl hS hSlopes hSep

/-- Actual finite mixed-pattern count in the parameter interval [R,X].
Values in the original progression are q*n+r, not the parameter n. -/
def mixedProgressionCount (S : FiniteAffineSystem) (F : List AffineForm)
    (q r R X : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc R X).filter (fun n =>
    S.PrimePatternAt (q*n+r) ∧ ∀ K ∈ F, ¬ (K.eval (q*n+r)).Prime)).card

theorem mixedProgressionCount_eq_affineCount
    (S : FiniteAffineSystem) (F : List AffineForm)
    (q r B R X : ℕ) (hReady : MixedProgressionReady S F q r B)
    (hBR : B ≤ R) :
    mixedProgressionCount S F q r R X =
      affineTailPrimePatternCount (progressionSystem S q r) R X := by
  classical
  unfold mixedProgressionCount affineTailPrimePatternCount
  congr 1
  ext n
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hn,hp,_⟩
    exact ⟨hn,(progression_pattern_iff S q r n).mpr hp⟩
  · rintro ⟨hn,hp⟩
    exact ⟨hn,(progression_pattern_iff S q r n).mp hp,
      hReady.2.2.2 n (hBR.trans (Finset.mem_Icc.mp hn).1)⟩

/-- The correlation lower bound applies to the actual mixed prime/composite
count, not merely to a set containing some prime hits.
No uniformity in S,F,q,r is claimed. -/
theorem COFINAL_CORRELATION_TO_MIXED_PROGRESSION_ABUNDANCE
    (hAll : AllAffineCofinalPositive)
    (S : FiniteAffineSystem) (hS : S.Eligible)
    (F : List AffineForm) (hSlopes : ∀ K ∈ F, 0 < K.slope)
    (hSep : ∀ K ∈ F, SeparatedFrom S K) :
    ∃ q r B : ℕ, MixedProgressionReady S F q r B ∧
      ∃ c : ℝ, 0 < c ∧ ∀ R : ℕ, ∃ X : ℕ,
        max B R ≤ X ∧ 2 ≤ X ∧
          (c * (X : ℝ)) /
            ((2 * Real.log (X : ℝ)) ^ (progressionSystem S q r).forms.card) ≤
            (mixedProgressionCount S F q r (B+1) X : ℝ) := by
  obtain ⟨q,r,B,hReady⟩ :=
    MIXED_PROGRESSION_CERTIFICATE_EXISTS S hS F hSlopes hSep
  let T := progressionSystem S q r
  have hT : T.Eligible := hReady.2.2.1
  obtain ⟨c,hc,hCount⟩ :=
    COFINAL_POSITIVE_CORRELATION_TO_TAIL_ABUNDANCE T hT.2.1 (hAll T hT)
  refine ⟨q,r,B,hReady,c,hc,?_⟩
  intro R
  obtain ⟨X,hX,hX2,hLower⟩ := hCount B R
  refine ⟨X,hX,hX2,?_⟩
  rw [mixedProgressionCount_eq_affineCount S F q r B (B+1) X hReady (by omega)]
  exact hLower

#print axioms MIXED_PROGRESSION_CERTIFICATE_EXISTS
#print axioms mixedProgressionCount_eq_affineCount
#print axioms COFINAL_CORRELATION_TO_MIXED_PROGRESSION_ABUNDANCE

end MasterPackage.MixedProgressionCertificate
