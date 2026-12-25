import NOWHERE_DENSE_SPECTRAL_SET.AxisSpectrumFamily

/-! Compact, exact modular Fourier interpolation for the native binary
24-point seed. No search over a second spectral carrier is assumed. -/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace NowhereDenseSpectralNative
open scoped BigOperators

def axisWordDot (v z : ℕ) : ℤ :=
  ∑ j : Fin 11, ((binaryWord (d := 11) v j).val : ℤ) *
    ((binaryWord (d := 11) z j).val : ℤ)

def axisWordSign (v z : ℕ) : ℤ :=
  if axisWordDot v z % 2 = 0 then 1 else -1

def axisWalshU (z : ℕ) : ℤ :=
  ∑ u : Fin 24, axisWordSign (axisSpectrumCode 0 u) z

/-! Split the 11-bit words into low six and high five bits.
The 24 small masks per half are certified once, then combined
without recomputing eleven-coordinate products for every pair. -/

def axisLo (z : Fin 2048) : Fin 64 := ⟨z.val % 64,Nat.mod_lt _ (by decide)⟩
def axisHi (z : Fin 2048) : Fin 32 := ⟨z.val / 64,by have := z.isLt; omega⟩

def axisLoParity : Fin 24 → ℕ := ![0,12297829382473034410,14757395258967641292,6510615555426900570,18374966859414961920,6149008514797120170,6148914692668172970,12297829382473034410,12297829382473034410,0,0,14068186145234338620,72056494543077120,72056494543077120,18374966859414961920,6149008514797120170,12273810550958675370,72056494543077120,7393108928392436070,17298062221247451120,18374687574905061120,12273810550958675370,12273810550958675370,7595718148755986070]
def axisHiParity : Fin 24 → ℕ := ![0,0,0,0,0,0,0,2863311530,3435973836,4042322160,4278255360,1771465110,1431677610,859032780,2576967270,2576967270,2576967270,2576967270,2576967270,2576967270,2576967270,1768527510,1721342310,4027518960]

def axisLoDot (u : Fin 24) (r : Fin 64) : ℤ :=
  ∑ j : Fin 6, ((binaryWord (d := 11) (axisSpectrumCode 0 u)
    (Fin.castAdd 5 j)).val : ℤ) * ((binaryWord (d := 6) r.val j).val : ℤ)

def axisHiDot (u : Fin 24) (r : Fin 32) : ℤ :=
  ∑ j : Fin 5, ((binaryWord (d := 11) (axisSpectrumCode 0 u)
    (Fin.natAdd 6 j)).val : ℤ) * ((binaryWord (d := 5) r.val j).val : ℤ)

theorem NDS_axis_split_bits :
    ∀ z : Fin 2048,
      (∀ j : Fin 6, (binaryWord (d := 11) z.val (Fin.castAdd 5 j)).val =
        (binaryWord (d := 6) (axisLo z).val j).val) ∧
      (∀ j : Fin 5, (binaryWord (d := 11) z.val (Fin.natAdd 6 j)).val =
        (binaryWord (d := 5) (axisHi z).val j).val) := by decide

theorem NDS_axis_lo_parity :
    ∀ u : Fin 24, ∀ r : Fin 64, axisLoDot u r % 2 =
      (if (axisLoParity u).testBit r.val then 1 else 0) := by decide

theorem NDS_axis_hi_parity :
    ∀ u : Fin 24, ∀ r : Fin 32, axisHiDot u r % 2 =
      (if (axisHiParity u).testBit r.val then 1 else 0) := by decide

theorem NDS_axis_dot_split (u : Fin 24) (z : Fin 2048) :
    axisWordDot (axisSpectrumCode 0 u) z.val =
      axisLoDot u (axisLo z) + axisHiDot u (axisHi z) := by
  unfold axisWordDot axisLoDot axisHiDot
  rw [Fin.sum_univ_add (a := 6) (b := 5)]
  congr 1
  · apply Finset.sum_congr rfl
    intro j _
    rw [(NDS_axis_split_bits z).1 j]
  · apply Finset.sum_congr rfl
    intro j _
    rw [(NDS_axis_split_bits z).2 j]

def axisFastSign (u : Fin 24) (z : Fin 2048) : ℤ :=
  if (axisLoParity u).testBit (axisLo z).val =
    (axisHiParity u).testBit (axisHi z).val then 1 else -1

theorem NDS_axis_fast_sign (u : Fin 24) (z : Fin 2048) :
    axisWordSign (axisSpectrumCode 0 u) z.val = axisFastSign u z := by
  unfold axisWordSign axisFastSign
  rw [NDS_axis_dot_split,Int.add_emod,NDS_axis_lo_parity,NDS_axis_hi_parity]
  cases (axisLoParity u).testBit (axisLo z).val <;>
    cases (axisHiParity u).testBit (axisHi z).val <;> decide

def axisFastWalsh (z : Fin 2048) : ℤ :=
  ∑ u : Fin 24, axisFastSign u z

/-- Each row of each bitplane is a 64-bit mask.
Encode scaled Walsh values -2,...,3 as unsigned values 0,...,5. -/
def axisScalePlane0 : Fin 32 → ℕ := ![1558817493405960705,11679264994726532128,11679264994726532128,4614116029344915540,81216887027442240,2306125721276585224,2306125721276585224,6091716635723434005,81216887027442240,2306125721276585224,2306125721276585224,6091716635723434005,4614116029344915540,594545556232143242,594545556232143242,1558817493405960705,2329579403811504136,110936686336280640,110936686336280640,9944231147147171234,582394853239051402,4657293850960759380,4657293850960759380,11691415697719623968,582394853239051402,4657293850960759380,4657293850960759380,11691415697719623968,9944231147147171234,6061996836414595605,6061996836414595605,2329579403811504136]
def axisScalePlane1 : Fin 32 → ℕ := ![18446735187405403562,18446744073709485823,18446744073709485823,13789459109052940286,18446592336809383402,18446744073575333879,18446744073575333879,12384898974195120127,18446592336809383402,18446744073575333879,18446744073575333879,12384898974195120127,13832619338482669054,17852198517477474165,17852198517477474165,12321839508105426431,18446461499085613815,18437736870159841258,18437736870159841258,16140900927056904191,17870283284731068021,13835049259189106174,13835049259189106174,18428659306455891967,17870283284731068021,13835049259189106174,13835049259189106174,18428659306455891967,8502795500917882709,12393754440844662271,12393754440844662271,18423007816550694903]
def axisScalePlane2 : Fin 32 → ℕ := ![90211090517,65792,65792,45598946229223425,4294967317,0,0,9007199254740992,4294967317,0,0,9007199254740992,1,0,0,0,282574489720064,9007203549708309,9007203549708309,2305843146652647424,65792,1,1,0,65792,1,1,0,0,0,0,0]

def axisWalshScaled (z : ℕ) : ℤ :=
  if h : z < 2048 then
    let x : Fin 2048 := ⟨z,h⟩
    (if (axisScalePlane0 (axisHi x)).testBit (axisLo x).val then 1 else 0) +
    (if (axisScalePlane1 (axisHi x)).testBit (axisLo x).val then 2 else 0) +
    (if (axisScalePlane2 (axisHi x)).testBit (axisLo x).val then 4 else 0) - 2
  else 0

theorem NDS_axis_fast_lookup :
    ∀ z : Fin 2048, axisFastWalsh z = 8 * axisWalshScaled z.val := by decide

theorem NDS_axis_scaled_lookup (z : Fin 2048) :
    axisWalshU z.val = 8 * axisWalshScaled z.val := by
  rw [← NDS_axis_fast_lookup z]
  unfold axisWalshU axisFastWalsh
  apply Finset.sum_congr rfl
  intro u _
  exact NDS_axis_fast_sign u z

def axisTranslateCode (x : Fin 2048) (i : Fin 24) : ℕ :=
  x.val ^^^ axisCarrierCode 0 i

private theorem axisCarrierCode_bound :
    ∀ i : Fin 24, axisCarrierCode 0 i < 2048 := by decide

theorem NDS_axis_translate_bound (x : Fin 2048) (i : Fin 24) :
    axisTranslateCode x i < 2048 := by
  exact Nat.xor_lt_two_pow (n := 11) x.isLt (axisCarrierCode_bound i)

def axisInterpWeight (x : Fin 2048) (i : Fin 24) : ℤ :=
  axisWalshScaled (axisTranslateCode x i)

def axisInterpBit (x : Fin 2048) (i : Fin 24) (j : Fin 11) : ℤ :=
  ((binaryWord (d := 11) (axisTranslateCode x i) j).val : ℤ)

theorem NDS_axis_scaled_sum :
    ∀ x : Fin 2048, (∑ i : Fin 24, axisInterpWeight x i) = 3 := by decide

/-- A single XOR word records all eleven coordinate parities. -/
def axisWeightedCode (x : Fin 2048) (i : Fin 24) : ℕ :=
  if axisInterpWeight x i % 2 = 0 then 0 else axisTranslateCode x i

def axisCodeXor : List ℕ → ℕ
  | [] => 0
  | z :: zs => z ^^^ axisCodeXor zs

theorem NDS_axis_scaled_xor :
    ∀ x : Fin 2048, axisCodeXor (List.ofFn (axisWeightedCode x)) = 0 := by decide

private theorem axisCodeXor_bit (xs : List ℕ) (j : Fin 11) :
    (binaryWord (d := 11) (axisCodeXor xs) j).val =
      (xs.map (fun x => (binaryWord (d := 11) x j).val)).sum % 2 := by
  induction xs with
  | nil => simp [axisCodeXor,binaryWord]
  | cons z zs ih =>
    simp only [axisCodeXor,List.map_cons,List.sum_cons,NDS_binaryWord_xor,ih]
    omega

private theorem sum_int_mod2_eq {I : Type} (S : Finset I) (f g : I → ℤ)
    (h : ∀ i ∈ S, f i % 2 = g i % 2) :
    (∑ i ∈ S, f i) % 2 = (∑ i ∈ S, g i) % 2 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha,Finset.sum_insert ha]
    have h₁ := h a (Finset.mem_insert_self _ _)
    have h₂ := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    omega

/-- All eleven weighted bit parities follow from one XOR check,
with no elevenfold re-evaluation of the coefficient lookup. -/
theorem NDS_axis_scaled_bit_even (x : Fin 2048) (j : Fin 11) :
    (∑ i : Fin 24, axisInterpWeight x i * axisInterpBit x i j) % 2 = 0 := by
  have hb := axisCodeXor_bit (List.ofFn (axisWeightedCode x)) j
  rw [NDS_axis_scaled_xor x] at hb
  simp only [List.map_ofFn,Function.comp_def,List.sum_ofFn] at hb
  have hz : (binaryWord (d := 11) 0 j).val = 0 := by simp [binaryWord]
  rw [hz] at hb
  let G (i : Fin 24) : ℤ :=
    ((binaryWord (d := 11) (axisWeightedCode x i) j).val : ℤ)
  have he : (∑ i : Fin 24, G i) % 2 = 0 := by
    have hc : (∑ i : Fin 24, G i) =
        ((∑ i : Fin 24, (binaryWord (d := 11) (axisWeightedCode x i) j).val : ℕ) : ℤ) := by
      simp [G,Nat.cast_sum]
    rw [hc]
    omega
  have ht (i : Fin 24) :
      (axisInterpWeight x i * axisInterpBit x i j) % 2 = G i % 2 := by
    by_cases h : axisInterpWeight x i % 2 = 0
    · have hg : G i = 0 := by simp [G,axisWeightedCode,h,binaryWord]
      rw [Int.mul_emod,h,hg]
      norm_num
    · have h₁ : axisInterpWeight x i % 2 = 1 := by omega
      have hg : G i = axisInterpBit x i j := by simp [G,axisWeightedCode,h,axisInterpBit]
      rw [Int.mul_emod,h₁,hg]
      simp
  rw [sum_int_mod2_eq Finset.univ
    (fun i => axisInterpWeight x i * axisInterpBit x i j) G (fun i _ => ht i)]
  exact he

private theorem sign_expand (v z : ℕ) :
    axisWordSign v z = 1 - 2 * axisWordDot v z +
      4 * (axisWordDot v z / 2) := by
  unfold axisWordSign
  split <;> omega

theorem NDS_axis_weighted_dot_even (x v : Fin 2048) :
    (∑ i : Fin 24, axisInterpWeight x i *
      axisWordDot v.val (axisTranslateCode x i)) % 2 = 0 := by
  let c := axisInterpWeight x
  let b := axisInterpBit x
  let a (j : Fin 11) : ℤ := ((binaryWord (d := 11) v.val j).val : ℤ)
  let T (j : Fin 11) : ℤ := ∑ i : Fin 24, c i * b i j
  have he (j : Fin 11) : T j = 2 * (T j / 2) := by
    have hh := NDS_axis_scaled_bit_even x j
    change T j % 2 = 0 at hh
    omega
  have hsum : (∑ i : Fin 24, c i * axisWordDot v.val (axisTranslateCode x i)) =
      ∑ j : Fin 11, a j * T j := by
    simp only [axisWordDot,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    unfold T
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change c i * (a j * b i j) = a j * (c i * b i j)
    ring
  change (∑ i : Fin 24, c i * axisWordDot v.val (axisTranslateCode x i)) % 2 = 0
  rw [hsum]
  have hdiv : (∑ j : Fin 11, a j * T j) =
      2 * (∑ j : Fin 11, a j * (T j / 2)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    calc
      a j * T j = a j * (2 * (T j / 2)) := congrArg (a j * ·) (he j)
      _ = 2 * (a j * (T j / 2)) := by ring
  rw [hdiv]
  omega

theorem NDS_axis_scaled_interpolation_mod4 (x v : Fin 2048) :
    (∑ i : Fin 24, axisInterpWeight x i *
      axisWordSign v.val (axisTranslateCode x i)) % 4 = 3 := by
  let c := axisInterpWeight x
  let D (i : Fin 24) := axisWordDot v.val (axisTranslateCode x i)
  have he := NDS_axis_weighted_dot_even x v
  change (∑ i : Fin 24, c i * D i) % 2 = 0 at he
  have hs := NDS_axis_scaled_sum x
  change (∑ i : Fin 24, c i) = 3 at hs
  change (∑ i : Fin 24, c i * axisWordSign v.val (axisTranslateCode x i)) % 4 = 3
  have h : (∑ i : Fin 24, c i * axisWordSign v.val (axisTranslateCode x i)) =
      (∑ i : Fin 24, c i) - 2 * (∑ i : Fin 24, c i * D i) +
        4 * (∑ i : Fin 24, c i * (D i / 2)) := by
    calc
      _ = ∑ i : Fin 24, (c i - 2 * (c i * D i) +
          4 * (c i * (D i / 2))) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [sign_expand]
        change c i * (1 - 2 * D i + 4 * (D i / 2)) = _
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,
          ← Finset.mul_sum,← Finset.mul_sum]
  rw [h,hs]
  omega

def axisInterpolationSum (x v : Fin 2048) : ℤ :=
  ∑ i : Fin 24, axisWalshU (axisTranslateCode x i) *
    axisWordSign v.val (axisTranslateCode x i)

theorem NDS_axis_interpolation_mod32 (x v : Fin 2048) :
    axisInterpolationSum x v % 32 = 24 := by
  have hh (i : Fin 24) : axisWalshU (axisTranslateCode x i) =
      8 * axisInterpWeight x i := by
    let z : Fin 2048 := ⟨axisTranslateCode x i,NDS_axis_translate_bound x i⟩
    exact NDS_axis_scaled_lookup z
  unfold axisInterpolationSum
  simp_rw [hh,mul_assoc]
  rw [← Finset.mul_sum]
  have h := NDS_axis_scaled_interpolation_mod4 x v
  omega

theorem NDS_axis_no_negative_unit (x v : Fin 2048) :
    axisInterpolationSum x v ≠ -24 := by
  intro h
  have hm := NDS_axis_interpolation_mod32 x v
  rw [h] at hm
  norm_num at hm

#print axioms NDS_axis_fast_sign
#print axioms NDS_axis_fast_lookup
#print axioms NDS_axis_scaled_lookup
#print axioms NDS_axis_scaled_xor
#print axioms NDS_axis_scaled_bit_even
#print axioms NDS_axis_weighted_dot_even
#print axioms NDS_axis_interpolation_mod32
#print axioms NDS_axis_no_negative_unit

end NowhereDenseSpectralNative
