import BKQRH_ODD_ZETA_IRRATIONALITY.Spine.DiskElementary
import BKQRH_ODD_ZETA_IRRATIONALITY.Spine.DiskRising
import BKQRH_ODD_ZETA_IRRATIONALITY.Spine.DiskQuartic
import BKQRH_ODD_ZETA_IRRATIONALITY.Spine.DiskSamples

/-!
A finite expression for each Taylor coefficient. The inputs to the
arithmetic are logarithms and complex exponentials at integers 1 to 16.
The comparisons at the end of the file still require rigorous bounds.
-/

noncomputable section
namespace BKQ

private def emBracket (a : ℂ) : ℂ :=
  1 / 2 + 16 / (a - 1) + ∑ j ∈ Finset.Icc 1 6, emCorrection a j

def emBracketD (a : ℂ) (n : ℕ) : ℂ :=
  (if n = 0 then 1 / 2 else 0) +
    16 * (-1 : ℂ)^n * (n.factorial : ℂ) / (a - 1)^(n+1) +
      ∑ j ∈ Finset.Icc 1 6, (emEven j : ℂ) * emRiseD a (2*j-1) n /
        (((2*j).factorial : ℂ) * 16 ^ (2*j-1))

def emFiniteCoeff (a : ℂ) (n : ℕ) : ℂ :=
  (n.factorial : ℂ)⁻¹ *
    ((∑ k ∈ Finset.Ico (1 : ℕ) 16, (-(Real.log k : ℂ)) ^ n * emPower k a) +
      ∑ i ∈ Finset.range (n+1), (n.choose i : ℂ) *
        ((-(Real.log (16 : ℕ) : ℂ)) ^ i * emPower 16 a) * emBracketD a (n-i))

private theorem emBracket_smooth (a : ℂ) (ha : a ≠ 1) (n : ℕ) :
    ContDiffAt ℂ n (fun z : ℂ => emBracket (a + z)) 0 := by
  have hn : a + 0 - 1 ≠ 0 := by rw [add_zero]; exact sub_ne_zero.mpr ha
  unfold emBracket emCorrection emRising
  fun_prop (disch := assumption)

private theorem emBracketD_eq (a : ℂ) (ha : a ≠ 1) (n : ℕ) :
    iteratedDeriv n (fun z : ℂ => emBracket (a + z)) 0 = emBracketD a n := by
  have hn : a + 0 - 1 ≠ 0 := by rw [add_zero]; exact sub_ne_zero.mpr ha
  have hp : ContDiffAt ℂ n (fun z : ℂ => 16 / (a + z - 1)) 0 := by
    fun_prop (disch := assumption)
  have hc : ContDiffAt ℂ n (fun _ : ℂ => (1 / 2 : ℂ)) 0 := contDiffAt_const
  have hcp : ContDiffAt ℂ n (fun z : ℂ => 1 / 2 + 16 / (a + z - 1)) 0 := hc.add hp
  have hj : ∀ j ∈ Finset.Icc (1 : ℕ) 6,
      ContDiffAt ℂ n (fun z : ℂ => emCorrection (a+z) j) 0 := by
    intro j _
    unfold emCorrection emRising
    fun_prop
  have hs : ContDiffAt ℂ n
      (fun z : ℂ => ∑ j ∈ Finset.Icc 1 6, emCorrection (a + z) j) 0 := by
    unfold emCorrection emRising
    fun_prop
  have hh : iteratedDeriv n (fun _ : ℂ => (1 / 2 : ℂ)) 0 =
      if n = 0 then 1 / 2 else 0 := by
    exact iteratedDeriv_const
  unfold emBracket emBracketD
  rw [iteratedDeriv_fun_add hcp hs, iteratedDeriv_fun_add hc hp, hh,
    emPole_deriv a ha, iteratedDeriv_fun_sum (f := fun j z => emCorrection (a + z) j) hj]
  simp only [emCorrection_deriv]

private theorem em_shift_smooth (a : ℂ) (ha : a ≠ 1) (n : ℕ) :
    ContDiffAt ℂ n (fun z : ℂ => diskEM (a+z)) 0 := by
  have hn : a + 0 - 1 ≠ 0 := by rw [add_zero]; exact sub_ne_zero.mpr ha
  unfold diskEM emPower emCorrection emRising
  fun_prop (disch := assumption)

theorem emFiniteCoeff_eq (a : ℂ) (ha : a ≠ 1) (n : ℕ) :
    diskCoeff (fun z => diskEM (a + z)) n = emFiniteCoeff a n := by
  have hpow (k : ℕ) : ContDiffAt ℂ n (fun z : ℂ => emPower k (a + z)) 0 := by
    unfold emPower
    fun_prop
  have hsum : ContDiffAt ℂ n
      (fun z : ℂ => ∑ k ∈ Finset.Ico 1 16, emPower k (a + z)) 0 := by
    unfold emPower
    fun_prop
  have hbr := emBracket_smooth a ha n
  have hprod : ContDiffAt ℂ n
      (fun z : ℂ => emPower 16 (a+z) * emBracket (a+z)) 0 := (hpow 16).mul hbr
  change (n.factorial : ℂ)⁻¹ * iteratedDeriv n
    (fun z => (∑ k ∈ Finset.Ico 1 16, emPower k (a+z)) +
      emPower 16 (a+z) * emBracket (a+z)) 0 = _
  rw [iteratedDeriv_fun_add hsum hprod,
    iteratedDeriv_fun_sum (f := fun k z => emPower k (a + z)) (fun k _ => hpow k),
    iteratedDeriv_fun_mul (hpow 16) hbr]
  simp only [emPower_deriv, emBracketD_eq a ha, emFiniteCoeff]

private theorem diskCoeff_sub {f g : ℂ → ℂ} (n : ℕ)
    (hf : ContDiffAt ℂ n f 0) (hg : ContDiffAt ℂ n g 0) :
    diskCoeff (fun z => f z - g z) n = diskCoeff f n - diskCoeff g n := by
  unfold diskCoeff
  rw [iteratedDeriv_fun_sub hf hg, mul_sub]

def FiniteDiskTests : Prop :=
  ∀ n : ℕ, n < 13 →
    ‖emFiniteCoeff center n - emACoeff n - sampleA n‖ ≤ 1 / 1000000 ∧
    ‖emFiniteCoeff center n - emFiniteCoeff (center - 1) n - emJCoeff n - sampleJ n‖ ≤
      1 / 1000000

theorem sampleAccuracy_of_finite (ht : FiniteDiskTests) : DiskSampleAccuracy := by
  intro n hn
  have hc : center ≠ 1 := by
    intro he
    have := congrArg Complex.im he
    norm_num [center, Complex.mul_im] at this
  have hc' : center - 1 ≠ 1 := by
    intro he
    have := congrArg Complex.im he
    norm_num [center, Complex.mul_im] at this
  have hp := em_shift_smooth center hc n
  have hq := em_shift_smooth (center - 1) hc' n
  have hu : ContDiffAt ℂ n (fun z => diskEM (center + z) - diskEM (center - 1 + z)) 0 :=
    hp.sub hq
  have ha : ContDiffAt ℂ n diskA 0 := by unfold diskA; fun_prop
  have hj : ContDiffAt ℂ n diskJ 0 := by unfold diskJ; fun_prop
  have he : emErrorJ = fun z =>
      diskEM (center + z) - diskEM (center - 1 + z) - diskJ z := by
    funext z
    rw [emErrorJ, show center - 1 + z = center + z - 1 by ring]
  unfold emErrorA
  rw [he, diskCoeff_sub n hp ha, diskCoeff_sub n hu hj,
    diskCoeff_sub n hp hq, emFiniteCoeff_eq center hc, emFiniteCoeff_eq _ hc',
    emACoeff_eq, emJCoeff_eq]
  exact ht n hn

end BKQ
end
