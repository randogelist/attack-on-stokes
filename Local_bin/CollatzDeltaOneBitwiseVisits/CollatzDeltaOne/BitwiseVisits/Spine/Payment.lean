import CollatzDeltaOne.BitwiseVisits.Spine.Numbers

/-! BitwiseVisits §§7–8. Exact fee arithmetic at branch 77.
These rational inequalities do not assert that physical terminals exist,
or that this branch minimizes the search over all branches. -/
namespace CollatzDeltaOne.BitwiseVisits.Projection
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 120000

def unitScale : ℕ := 10^30
def kProd : ℕ :=
  999948588798996962016257947220 *
  999783796375261953469431148031 *
  999750768146929222203317576693 *
  999333946778242373855770765058 *
  999069929674284499421492362346
def dProd : ℕ :=
  5143940282111122179128872571998 *
  4788089849296230249427428341957 *
  4788211709392632300890928002548 *
  4555320541439427796833326300499 *
  4434941336753481406207650642577
def cProd : ℕ :=
  424042656774 * 395407722891 * 343008254704 * 325430858683 * 356187166892
def vProd : ℕ :=
  34452295557 * 58900905229 * 90651990772 * 135214522107 * 209219475168
def arms : ℕ :=
  5681228827259315 * 5681373418341301 * 5681518013103227 *
  5209092197010021 * 5210060668504021

def score : ℕ := (unitScale - 489608371407255350493820620776)^33 * 2^6603

/-- S from the selected branch, prior to any decimal truncation. -/
def source : Ratio :=
  ⟨3^531 * arms * (13 * 255 * score) * cProd^33 * 342000000 * kProd^33 * unitScale^5,
   128 * 2^55028 * 10^75 * vProd^33 * 1124847074838 * unitScale^198 * dProd⟩

def room : Ratio := ⟨2^55 * 257692669035931853157, 3 * 10^24⟩
def mass : Ratio := room.times source
def width (k : ℕ) : Ratio := ⟨693147180559945309417234, k * 10^24⟩
def multiplier : Ratio := ⟨2 * (2^72095 - 1), 2^72095 + 1⟩

theorem source_lower :
    (1174257509181521116282802 : ℝ) / 10^14257 < source.val := by
  have hh := Ratio.smaller ⟨1174257509181521116282802,10^14257⟩ source
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Ratio.val, Nat.cast_pow, Nat.cast_ofNat] using hh

theorem center_payment : centerQuote.val * (width 4).val < mass.val := by
  rw [← Ratio.times_val]
  exact Ratio.smaller (centerQuote.times (width 4)) mass
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem ordinary_payment : ordinaryQuote.val * (width 2).val < mass.val := by
  rw [← Ratio.times_val]
  exact Ratio.smaller (ordinaryQuote.times (width 2)) mass
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lower_payment : fastQuote.val < multiplier.val * mass.val := by
  rw [← Ratio.times_val]
  exact Ratio.smaller fastQuote (multiplier.times mass)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem gate_average :
    (8919050788391 + 8856817112596 + 8802296336857 + 8714099328616 +
     8701548692887 + 8648841320887 + 8581262808468 + 8654116398306 +
     8 * 672787447553 : ℕ) < 8 * 9407541545930 := by decide +kernel

theorem branch_fit :
    (2220 + 2991 + 8 * 2833 + 6603 : ℕ) = 34478 ∧
    (80162 + 2220 + 2991 + 8 * 2650 : ℕ) = 72095 + 34478 ∧
    (427 + 8 * 144 + 7 : ℕ) < 1671 := by decide +kernel

end
end CollatzDeltaOne.BitwiseVisits.Projection
