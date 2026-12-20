import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXHeckeEuler
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX03Labels

/-!
# WX-01. The rational degree-one Euler input

The prime value is χ(p) / p^(it), also at bad primes. Its powers divided
by their exponents give the logarithmic coefficients. This determines
the source data for every modulus and shift independently of Grand.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX01

open Filter LanglandsAssembly TheEndOfRH ArithmeticFunction

/-- Bounded logarithmic coefficients determined by one parameter per prime. -/
structure LinearEuler (a : ℕ → ℂ) : Prop where
  support : ∀ n : ℕ, ¬ IsPrimePow n → a n = 0
  bounded : ∀ n : ℕ, n ≠ 0 → ‖a n‖ ≤ 1
  powers : ∀ p : ℕ, p.Prime → ∀ m : ℕ, 0 < m → a (p ^ m) = (a p) ^ m / (m : ℂ)

theorem LinearEuler.match_of_primes {a b : ℕ → ℂ} (ha : LinearEuler a) (hb : LinearEuler b)
    (agree : ∀ᶠ p : ℕ in atTop, p.Prime → a p = b p) (d : ℕ) :
    PrimeMatch a b d := by
  constructor
  · intro n hn
    by_contra h
    exact hn ((ha.support n h).trans (hb.support n h).symm)
  · filter_upwards [agree] with p hp
    intro h m hm _
    rw [ha.powers p h m hm, hb.powers p h m hm, hp h]
  · refine ⟨2, by norm_num, fun p hp m _ => ?_⟩
    have hn := pow_ne_zero m hp.ne_zero
    exact (norm_sub_le _ _).trans (by linarith [ha.bounded _ hn, hb.bounded _ hn])

/-- Agreement at the good primes suffices on the entire open strip
when both systems have degree one at each prime. -/
theorem EulerBranch.zero_iff_of_primes (U V : EulerBranch)
    (hu : LinearEuler U.coeff) (hv : LinearEuler V.coeff)
    (agree : ∀ᶠ p : ℕ in atTop, p.Prime → U.coeff p = V.coeff p)
    {s : ℂ} (hs : InCriticalStrip s) : U.value s = 0 ↔ V.value s = 0 := by
  obtain ⟨d, hd⟩ := exists_nat_gt (1 / s.re)
  have hd' := (one_div_pos.mpr hs.1).trans hd
  have hp := Nat.cast_pos.mp hd'
  exact U.zero_iff V (hu.match_of_primes hv agree d) hs hp
    ((one_div_lt hd' hs.1).mpr hd)

namespace DirichletTwist

variable (T : DirichletTwist)

def label : WX03.Label := ⟨T.modulus, T.nonzero, T.character⟩

def localValue (n : ℕ) : ℂ := T.character n / (n : ℂ) ^ ((T.shift : ℂ) * Complex.I)

def logCoeff (n : ℕ) : ℂ :=
  T.label.coeff n / (n : ℂ) ^ ((T.shift : ℂ) * Complex.I)

theorem coeff_prime {p : ℕ} (hp : p.Prime) : T.logCoeff p = T.localValue p :=
  congrArg (fun z : ℂ => z / (p : ℂ) ^ ((T.shift : ℂ) * Complex.I)) (T.label.coeff_prime hp)

theorem coeff_power {p m : ℕ} (hp : p.Prime) (hm : 0 < m) :
    T.logCoeff (p ^ m) = (T.localValue p) ^ m / (m : ℂ) := by
  have hl : (Real.log p : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.log_pos (by exact_mod_cast hp.one_lt)).ne'
  simp only [logCoeff, WX03.Label.coeff, label, localValue, vonMangoldt_apply_pow hm.ne',
    vonMangoldt_apply_prime hp,
    Nat.cast_pow, Real.log_pow, Complex.ofReal_mul, Complex.ofReal_natCast,
    ← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul, div_pow]
  rw [mul_div_mul_right _ _ hl, div_right_comm]
  have hcast : ((p ^ m : ℕ) : ZMod T.modulus) = (p : ZMod T.modulus) ^ m := Nat.cast_pow p m
  have hchar : T.character (p ^ m : ℕ) = T.character p ^ m :=
    (congrArg T.character hcast).trans (map_pow T.character (p : ZMod T.modulus) m)
  exact congrArg (fun z : ℂ => z / ((p : ℂ) ^ ((T.shift : ℂ) * Complex.I)) ^ m / (m : ℂ))
    hchar

theorem coeff_bound {n : ℕ} (hn : n ≠ 0) : ‖T.logCoeff n‖ ≤ 1 := by
  rcases (Nat.one_le_iff_ne_zero.mpr hn).eq_or_lt with he | h
  · subst n
    simp [logCoeff, WX03.Label.coeff]
  have hl : 0 < Real.log n := Real.log_pos (by exact_mod_cast h)
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hunit : ‖(n : ℂ) ^ ((T.shift : ℂ) * Complex.I)‖ = 1 := by
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn']
    simp
  rw [logCoeff, norm_div, hunit, div_one, WX03.Label.coeff, norm_div, norm_mul, Complex.norm_real,
    Complex.norm_real, Real.norm_of_nonneg vonMangoldt_nonneg, Real.norm_of_nonneg hl.le,
    div_le_iff₀ hl, one_mul]
  exact (mul_le_of_le_one_left vonMangoldt_nonneg (T.character.norm_le_one n)).trans
    vonMangoldt_le_log

theorem linear : LinearEuler T.logCoeff where
  support := by
    intro n hn
    simp [logCoeff, WX03.Label.coeff, vonMangoldt_eq_zero_iff.mpr hn]
  bounded := fun _ hn => T.coeff_bound hn
  powers := fun _ hp _ hm => by rw [T.coeff_prime hp, T.coeff_power hp hm]

theorem expansion : WX03.EulerLog T.logCoeff T.value := by
  refine ⟨by simp [logCoeff, WX03.Label.coeff], fun s hs => ⟨?_, ?_⟩⟩
  · exact LSeriesSummable_of_bounded_of_one_lt_re (fun n hn => T.coeff_bound hn) hs
  have hw : 1 < (twistPoint T.shift s).re := by simpa [twistPoint] using hs
  change T.label.value (twistPoint T.shift s) = Complex.exp (LSeries T.logCoeff s)
  rw [(T.label.eulerLog.right _ hw).2]
  apply congrArg Complex.exp
  unfold LSeries
  refine tsum_congr fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · rfl
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, twistPoint,
    Complex.cpow_add _ _ hn', logCoeff]
  simp only [div_eq_mul_inv, mul_inv_rev, mul_assoc]

theorem analytic {s : ℂ} (h : twistPoint T.shift s ≠ 1) : AnalyticAt ℂ T.value s := by
  have ha := T.label.regular.analyticOnNhd isClosed_singleton.isOpen_compl
  exact (ha (twistPoint T.shift s) h).comp ((twistPoint_diff T.shift).analyticAt s)

def branch : EulerBranch where
  value := T.value
  coeff := T.logCoeff
  expansion := T.expansion
  strip := fun _ hs => T.analytic (strip_avoids_pole (twistPoint_strip _ hs))
  edge := by
    filter_upwards [eventually_gt_atTop (-T.shift)] with t ht
    apply T.analytic
    intro h
    have hi := congrArg Complex.im h
    simp [twistPoint] at hi
    linarith

end DirichletTwist

/-- A target realization by local parameters. The choice is made for
each primitive character and real shift, before any zero is given. -/
def PrimitiveEulerImages (F : LanglandsFamily) : Prop :=
  ∀ (d : PrimitiveDirichletFactor) (t : ℝ),
    let T : DirichletTwist := ⟨d.modulus, d.nonzero, d.character, t⟩
    ∃ (g : F.Datum) (V : EulerBranch), LinearEuler V.coeff ∧
      (∀ᶠ p : ℕ in atTop, p.Prime → T.localValue p = V.coeff p) ∧
      (∀ s, InCriticalStrip s → V.value s = 0 → F.nontrivialZero g s)

theorem primitive_euler_cover {F : LanglandsFamily} (h : PrimitiveEulerImages F) :
    ZeroCover twistedPrimitiveMarks (grandMarked F) := by
  intro P s hs
  change PrimitiveDirichletFactor × ℝ at P
  obtain ⟨d, t⟩ := P
  change InCriticalStrip s ∧ twistedCompletion d t s = 0 at hs
  let T : DirichletTwist := ⟨d.modulus, d.nonzero, d.character, t⟩
  obtain ⟨g, V, hv, hagree, hm⟩ := h d t
  have he : ∀ᶠ p : ℕ in atTop, p.Prime → T.branch.coeff p = V.coeff p := by
    filter_upwards [hagree] with p hp
    intro hprime
    exact (T.coeff_prime hprime).trans (hp hprime)
  refine ⟨g, hm s hs.1 ((T.branch.zero_iff_of_primes V T.linear hv he hs.1).mp ?_)⟩
  exact (twistedCompletion_zero_iff d t hs.1).mp hs.2

theorem twisted_euler_cover {F : LanglandsFamily} (h : PrimitiveEulerImages F) :
    ZeroCover twistedCharacters.marked (grandMarked F) :=
  conductor_cover.trans (primitive_euler_cover h)

#print axioms LinearEuler.match_of_primes
#print axioms EulerBranch.zero_iff_of_primes
#print axioms DirichletTwist.linear
#print axioms DirichletTwist.expansion
#print axioms DirichletTwist.branch
#print axioms primitive_euler_cover
#print axioms twisted_euler_cover

end Secondgen.Admission.OddURH.WX01

end
