import NOWHERE_DENSE_SPECTRAL_SET.AxisSpectrumFamily

/-! PreLean successor: no full-word Walsh table or translated XOR sweep.
The two inputs are the doubly-even binary column code and orthogonal
24-point carrier. The triangular basis is its own inverse modulo two.
This sibling deliberately does not import AxisModularInterpolation. -/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace NowhereDenseSpectralNative.AxisModularAlgebraic
open scoped BigOperators

def wordBit (z : ℕ) (j : Fin 11) : ℤ :=
  ((binaryWord (d := 11) z j).val : ℤ)

def wordDot (v z : ℕ) : ℤ :=
  ∑ j : Fin 11, wordBit v j * wordBit z j

def wordSign (v z : ℕ) : ℤ :=
  if wordDot v z % 2 = 0 then 1 else -1

def walsh (z : ℕ) : ℤ :=
  ∑ u : Fin 24, wordSign (axisSpectrumCode 0 u) z

private theorem bit_cases (z : ℕ) (j : Fin 11) :
    wordBit z j = 0 ∨ wordBit z j = 1 := by
  unfold wordBit
  have h := (binaryWord (d := 11) z j).isLt
  omega

private theorem bit_xor (x y : ℕ) (j : Fin 11) :
    wordBit (x ^^^ y) j = (wordBit x j + wordBit y j) % 2 := by
  unfold wordBit
  exact_mod_cast NDS_binaryWord_xor x y j

private theorem sum_mod2_eq {I : Type} (S : Finset I) (f g : I → ℤ)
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

private theorem sum_even {I : Type} (S : Finset I) (f : I → ℤ)
    (h : ∀ i ∈ S, f i % 2 = 0) : (∑ i ∈ S, f i) % 2 = 0 := by
  simpa using sum_mod2_eq S f (fun _ => 0) (by simpa using h)

private theorem emod_mul_congr (a b c d : ℤ)
    (ha : a % 2 = c % 2) (hb : b % 2 = d % 2) :
    (a*b) % 2 = (c*d) % 2 := by
  rw [Int.mul_emod a b 2, Int.mul_emod c d 2, ha,hb]

/-- These are the only spectrum moment checks for all Walsh divisibility. -/
theorem NDS_columns_four :
    ∀ j : Fin 11, (∑ u : Fin 24, wordBit (axisSpectrumCode 0 u) j) % 4 = 0 := by decide

theorem NDS_columns_even_intersection :
    ∀ j k : Fin 11, (∑ u : Fin 24, wordBit (axisSpectrumCode 0 u) j *
      wordBit (axisSpectrumCode 0 u) k) % 2 = 0 := by decide

def partialDot (S : Finset (Fin 11)) (u : Fin 24) (z : ℕ) : ℤ :=
  ∑ j ∈ S, wordBit (axisSpectrumCode 0 u) j * wordBit z j

private theorem partial_overlap (S : Finset (Fin 11)) (j : Fin 11) (z : ℕ) :
    (∑ u : Fin 24, (partialDot S u z % 2) *
      wordBit (axisSpectrumCode 0 u) j) % 2 = 0 := by
  let B (u : Fin 24) (k : Fin 11) := wordBit (axisSpectrumCode 0 u) k
  let X (k : Fin 11) := wordBit z k
  change (∑ u : Fin 24, (partialDot S u z % 2)*B u j) % 2 = 0
  rw [sum_mod2_eq Finset.univ
    (fun u => (partialDot S u z % 2)*B u j)
    (fun u => partialDot S u z * B u j) (fun u _ =>
      emod_mul_congr _ _ _ _ (by simp) rfl)]
  have he : (∑ u : Fin 24, partialDot S u z * B u j) =
      ∑ k ∈ S, X k * (∑ u : Fin 24, B u k * B u j) := by
    unfold partialDot
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    change (B u k * X k)*B u j = X k*(B u k*B u j)
    ring
  rw [he]
  apply sum_even
  intro k _
  have h := NDS_columns_even_intersection k j
  change (∑ u : Fin 24, B u k*B u j) % 2 = 0 at h
  rw [Int.mul_emod,h]
  norm_num

private theorem add_bit_mod2 (a b : ℤ) (hb : b = 0 ∨ b = 1) :
    (a+b)%2 = a%2+b-2*(a%2)*b := by
  rcases hb with rfl | rfl
  · simp
  · omega

/-- A binary linear combination of doubly-even, pairwise
orthogonal columns is again doubly even. -/
theorem NDS_partial_weight_four (S : Finset (Fin 11)) (z : ℕ) :
    (∑ u : Fin 24, partialDot S u z % 2) % 4 = 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [partialDot]
  | @insert j S hj ih =>
    let B (u : Fin 24) := wordBit (axisSpectrumCode 0 u) j
    let X := wordBit z j
    let P (u : Fin 24) := partialDot S u z % 2
    have hc (u : Fin 24) : B u * X = 0 ∨ B u * X = 1 := by
      rcases bit_cases (axisSpectrumCode 0 u) j with h|h <;>
        rcases bit_cases z j with h'|h' <;> simp [B,X,h,h']
    have hsum : (∑ u : Fin 24, partialDot (insert j S) u z % 2) =
        (∑ u : Fin 24,P u) + X*(∑ u : Fin 24,B u) -
          (2*X)*(∑ u : Fin 24,P u*B u) := by
      calc
        _ = ∑ u : Fin 24, (P u + X*B u - (2*X)*(P u*B u)) := by
          apply Finset.sum_congr rfl
          intro u _
          unfold partialDot
          rw [Finset.sum_insert hj]
          change (B u*X+partialDot S u z)%2 = _
          rw [add_comm,add_bit_mod2 _ _ (hc u)]
          change P u + B u*X - 2*P u*(B u*X) = _
          ring
        _ = _ := by
          simp_rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum]
    have hcol := NDS_columns_four j
    have hov := partial_overlap S j z
    change (∑ u : Fin 24,B u)%4 = 0 at hcol
    change (∑ u : Fin 24,P u*B u)%2 = 0 at hov
    change (∑ u : Fin 24,P u)%4 = 0 at ih
    rw [hsum]
    rcases bit_cases z j with hz|hz
    · change X = 0 at hz
      rw [hz]
      omega
    · change X = 1 at hz
      rw [hz]
      omega

private theorem sign_parity (v z : ℕ) :
    wordSign v z = 1-2*(wordDot v z % 2) := by
  unfold wordSign
  split <;> omega

/-- Exact divisibility without the 2048-entry lookup. -/
theorem NDS_walsh_eight (z : ℕ) : walsh z % 8 = 0 := by
  have hp := NDS_partial_weight_four Finset.univ z
  have hh : walsh z = 24 - 2*(∑ u : Fin 24,partialDot Finset.univ u z % 2) := by
    unfold walsh
    simp_rw [sign_parity]
    simp only [wordDot,partialDot]
    rw [Finset.sum_sub_distrib,← Finset.mul_sum]
    norm_num
  rw [hh]
  omega

private theorem dot_xor_mod (v x y : ℕ) :
    wordDot v (x ^^^ y) % 2 = (wordDot v x + wordDot v y) % 2 := by
  unfold wordDot
  rw [← Finset.sum_add_distrib]
  apply sum_mod2_eq
  intro j _
  rw [bit_xor]
  rcases bit_cases v j with hv|hv <;> simp [hv]

private theorem sign_xor (v x y : ℕ) :
    wordSign v (x ^^^ y) = wordSign v x * wordSign v y := by
  unfold wordSign
  rw [dot_xor_mod,Int.add_emod]
  by_cases hx : wordDot v x % 2 = 0
  · by_cases hy : wordDot v y % 2 = 0
    · simp [hx,hy]
    · have h : wordDot v y % 2 = 1 := by omega
      simp [hx,hy,h]
  · have h : wordDot v x % 2 = 1 := by omega
    by_cases hy : wordDot v y % 2 = 0
    · simp [hx,h,hy]
    · have h' : wordDot v y % 2 = 1 := by omega
      simp [hx,h,hy,h']

def signMask : Fin 24 → ℕ := ![0,10130838,12647664,11098470,1036080,9803370,5659050,5858982,6658710,3981564,15926256,13373388,13578300,15977484,4144320,10839450,11184810,3161916,6968922,259020,16577280,9857622,5876058,6727014]
def maskSign (u i : Fin 24) : ℤ :=
  if (signMask u).testBit i.val then -1 else 1

theorem NDS_mask_sign :
    ∀ u i : Fin 24, wordSign (axisSpectrumCode 0 u) (axisCarrierCode 0 i) =
      maskSign u i := by decide

theorem NDS_mask_orthogonal :
    ∀ u v : Fin 24, (∑ i : Fin 24, maskSign u i * maskSign v i) =
      if u = v then 24 else 0 := by decide

private theorem translated_sign (u i : Fin 24) (x : ℕ) :
    wordSign (axisSpectrumCode 0 u) (x ^^^ axisCarrierCode 0 i) =
      wordSign (axisSpectrumCode 0 u) x * maskSign u i := by
  rw [sign_xor,NDS_mask_sign]

private theorem sign_square (v z : ℕ) : wordSign v z * wordSign v z = 1 := by
  unfold wordSign
  split <;> decide

/-- Exact adjoint row identity, obtained from the 24 small sign masks,
not a translated-word interpolation scan. -/
theorem NDS_walsh_adjoint (x : ℕ) (v : Fin 24) :
    (∑ i : Fin 24, walsh (x ^^^ axisCarrierCode 0 i) *
      wordSign (axisSpectrumCode 0 v) (x ^^^ axisCarrierCode 0 i)) = 24 := by
  calc
    _ = ∑ u : Fin 24, (wordSign (axisSpectrumCode 0 u) x *
          wordSign (axisSpectrumCode 0 v) x) *
          (∑ i : Fin 24,maskSign u i * maskSign v i) := by
      unfold walsh
      simp_rw [Finset.sum_mul,translated_sign]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro u _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = 24 := by
      simp_rw [NDS_mask_orthogonal]
      rw [Finset.sum_eq_single v]
      · simp [sign_square]
      · intro w _ hn
        simp [hn]
      · simp

private theorem zero_code : axisSpectrumCode 0 (0 : Fin 24) = 0 := by decide
private theorem zero_sign (z : ℕ) : wordSign 0 z = 1 := by
  simp [wordSign,wordDot,wordBit,binaryWord]

def basisCode : Fin 11 → ℕ := ![1,2,5,8,17,33,65,129,256,512,1112]
def basisIndex : Fin 11 → Fin 24 := ![1,2,3,4,5,6,7,8,9,10,12]
theorem NDS_basis_index : ∀ j : Fin 11, axisSpectrumCode 0 (basisIndex j) = basisCode j := by decide
theorem NDS_basis_inverse :
    ∀ j k : Fin 11, (∑ l : Fin 11,wordBit (basisCode j) l*wordBit (basisCode l) k)%2 =
      if j=k then 1 else 0 := by decide

private theorem sign_expand (v z : ℕ) :
    wordSign v z = 1 - 2*wordDot v z + 4*(wordDot v z/2) := by
  unfold wordSign
  split <;> omega

private theorem weighted_sign_mod4 (c : Fin 24 → ℤ) (z : Fin 24 → ℕ) (v : ℕ) :
    (∑ i : Fin 24,c i*wordSign v (z i))%4 =
    ((∑ i : Fin 24,c i)-2*(∑ i : Fin 24,c i*wordDot v (z i)))%4 := by
  have he : (∑ i : Fin 24,c i*wordSign v (z i)) =
      (∑ i : Fin 24,c i)-2*(∑ i : Fin 24,c i*wordDot v (z i))+
        4*(∑ i : Fin 24,c i*(wordDot v (z i)/2)) := by
    calc
      _ = ∑ i : Fin 24,(c i-2*(c i*wordDot v (z i))+
        4*(c i*(wordDot v (z i)/2))) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [sign_expand]
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum]
  rw [he]
  omega

private theorem weighted_dot_reorder (c : Fin 24 → ℤ) (z : Fin 24 → ℕ) (v : ℕ) :
    (∑ i : Fin 24,c i*wordDot v (z i)) =
      ∑ j : Fin 11,wordBit v j*(∑ i : Fin 24,c i*wordBit (z i) j) := by
  unfold wordDot
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- No carrier-specific XOR check: the basis moment system is invertible
modulo two, so all weighted dot products are even. -/
theorem NDS_basis_moments (c : Fin 24 → ℤ) (z : Fin 24 → ℕ)
    (h0 : (∑ i : Fin 24,c i)=3)
    (hb : ∀ b : Fin 11, (∑ i : Fin 24,c i*wordSign (basisCode b) (z i))=3)
    (v : ℕ) : (∑ i : Fin 24,c i*wordDot v (z i))%2=0 := by
  let T (k : Fin 11) := ∑ i : Fin 24,c i*wordBit (z i) k
  let B (j k : Fin 11) := wordBit (basisCode j) k
  have hr (j : Fin 11) : (∑ k : Fin 11,B j k*T k)%2=0 := by
    have h := weighted_sign_mod4 c z (basisCode j)
    rw [hb j,h0,weighted_dot_reorder] at h
    change (3:ℤ)%4 = (3-2*(∑ k : Fin 11,B j k*T k))%4 at h
    omega
  have ht (j : Fin 11) : T j%2=0 := by
    have he : (∑ l : Fin 11,B j l*(∑ k : Fin 11,B l k*T k))%2=0 := by
      apply sum_even
      intro l _
      rw [Int.mul_emod,hr l]
      norm_num
    have hswap : (∑ l : Fin 11,B j l*(∑ k : Fin 11,B l k*T k)) =
        ∑ k : Fin 11,(∑ l : Fin 11,B j l*B l k)*T k := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro l _
      ring
    rw [hswap] at he
    rw [sum_mod2_eq Finset.univ
      (fun k => (∑ l : Fin 11,B j l*B l k)*T k)
      (fun k => (if j=k then 1 else 0)*T k) (fun k _ => by
        apply emod_mul_congr
        · have hi := NDS_basis_inverse j k
          change (∑ l : Fin 11,B j l*B l k)%2 = _ at hi
          by_cases h : j=k <;> simp [h] at hi ⊢ <;> exact hi
        · rfl)] at he
    have hsingle : (∑ k : Fin 11,(if j=k then 1 else 0)*T k)=T j := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ h
        simp [Ne.symm h]
      · simp
    rw [hsingle] at he
    exact he
  rw [weighted_dot_reorder]
  apply sum_even
  intro j _
  change (wordBit v j*T j)%2=0
  rw [Int.mul_emod,ht j]
  norm_num

def interpSum (x v : ℕ) : ℤ :=
  ∑ i : Fin 24, walsh (x ^^^ axisCarrierCode 0 i) *
    wordSign v (x ^^^ axisCarrierCode 0 i)

/-- Same raw mod-32 interpolation target, with no table-defined weight. -/
theorem NDS_axis_interpolation_mod32_algebraic (x v : ℕ) :
    interpSum x v % 32 = 24 := by
  let z (i : Fin 24) := x ^^^ axisCarrierCode 0 i
  let c (i : Fin 24) := walsh (z i)/8
  have hc (i : Fin 24) : walsh (z i)=8*c i := by
    have h := NDS_walsh_eight (z i)
    unfold c
    omega
  have hrow (j : Fin 24) :
      (∑ i : Fin 24,c i*wordSign (axisSpectrumCode 0 j) (z i))=3 := by
    have h := NDS_walsh_adjoint x j
    change (∑ i : Fin 24,walsh (z i)*wordSign (axisSpectrumCode 0 j) (z i))=24 at h
    simp_rw [hc,mul_assoc] at h
    rw [← Finset.mul_sum] at h
    omega
  have h0 : (∑ i : Fin 24,c i)=3 := by
    have h := hrow 0
    simpa [zero_code,zero_sign] using h
  have hb (j : Fin 11) : (∑ i : Fin 24,c i*wordSign (basisCode j) (z i))=3 := by
    simpa only [NDS_basis_index] using hrow (basisIndex j)
  have he := NDS_basis_moments c z h0 hb v
  have h := weighted_sign_mod4 c z v
  rw [h0] at h
  have hs : (∑ i : Fin 24,c i*wordSign v (z i))%4=3 := by omega
  change (∑ i : Fin 24,walsh (z i)*wordSign v (z i))%32=24
  simp_rw [hc,mul_assoc]
  rw [← Finset.mul_sum]
  omega

theorem NDS_axis_no_negative_unit_algebraic (x v : ℕ) : interpSum x v ≠ -24 := by
  intro h
  have hm := NDS_axis_interpolation_mod32_algebraic x v
  rw [h] at hm
  norm_num at hm

#print axioms NDS_walsh_eight
#print axioms NDS_walsh_adjoint
#print axioms NDS_basis_moments
#print axioms NDS_axis_interpolation_mod32_algebraic
#print axioms NDS_axis_no_negative_unit_algebraic

end NowhereDenseSpectralNative.AxisModularAlgebraic
