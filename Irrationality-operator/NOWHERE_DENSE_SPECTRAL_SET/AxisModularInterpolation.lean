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

def axisScaleOneMask : ℕ := 4039625999694334298169557410913197613791331892583445749566561898924130818224811635890507156630315174089667415542043554064344593417150836064338758504381863230251093778714000184780019882289011108268724237624635249649226534823470588896930277367362421737906784154715252250997512077509750867803430888954982743257477290483081887596112855216971459256555470439370441152984980823427438826228118621535050328184011595941234323304960255085359443687341701028442351162523481924165148881419193598077201693535783535748694263592461584484056744408824668092012713603634129041140922076100091382055240551146886544638774491120593291706368
def axisScaleTwoMask : ℕ := 820186817651640487364942224844628713438071546156619438415325814493713972897070275078958837246619720387747151922672967833952181857447477362831485807437265710850260088631987019174281262826170886298790986278845687925038414543696154209362631401190051081879807629653282447008363133961628554282987662865013464445059681637575571570120653872418201015172276921186710994331956048844144625794911972702059991106442857375521755922646037224388542942020538059478367493770272675462264808293767633109818341895914389588
def axisScaleThreeMask : ℕ := 1
def axisScaleNegOneMask : ℕ := 41583748527537015449348597728025068917435173097136636306810510612181976220590073907150284459683516806322650136835649228441378208149537913964933506153935428291776571279016635077630118810254894388175735133834023745307329372130882150503321015474750062902105098209335555406399801650810608363239648652760571303548941865097125755074500597503310603489906210904011608752622410241781973532564428647130917997590771703842493793454201010578987599621397857091397184320498131458218657077998639705491345920810246819567920320425853841216930054027335497180115173971522948553752635976685618507741565234011112177953032632208168356352
def axisScaleNegTwoMask : ℕ := 194500905330256161608946196054645513984335887315191690708557952131954837013122882513961204889196819703616741360204652930786037255534428903097625091907382632646758085863358790133184776180115461864690805171472708081924458120191046940654018538201755300988163229580491691535542170255985032762780895107266786175618074595009691351602869829021513302399534875219612461855508385762827645022927438189465281507047800572371877440964213522973647513836565515236464761056748840769825538815642573895090606440988591696879802214257086030611276303128196739546634190260618545936392638664582498445426688

def axisWalshScaled (z : ℕ) : ℤ :=
  if axisScaleOneMask.testBit z then 1
  else if axisScaleTwoMask.testBit z then 2
  else if axisScaleThreeMask.testBit z then 3
  else if axisScaleNegOneMask.testBit z then -1
  else if axisScaleNegTwoMask.testBit z then -2 else 0

theorem NDS_axis_scaled_lookup :
    ∀ z : Fin 2048, axisWalshU z.val = 8 * axisWalshScaled z.val := by decide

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

#print axioms NDS_axis_scaled_lookup
#print axioms NDS_axis_scaled_xor
#print axioms NDS_axis_scaled_bit_even
#print axioms NDS_axis_weighted_dot_even
#print axioms NDS_axis_interpolation_mod32
#print axioms NDS_axis_no_negative_unit

end NowhereDenseSpectralNative
