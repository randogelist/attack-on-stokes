import NOWHERE_DENSE_SPECTRAL_SET.DelayedHoleChain

/-! Exact descendant geometry of the compressed delayed-hole chain.
An actual grid cell has a four-zero-digit subcell that is excluded
from every subsequent admissible finite stage. This is native
persistent-hole geometry, not an infinite arithmetic carrier. -/
set_option autoImplicit false
noncomputable section

namespace NowhereDenseSpectralNative

open scoped BigOperators

def binaryParent (a : GridIndex 4) : GridIndex 4 := fun i => a i / 2

def binaryDigit (a : GridIndex 4) : SwitchDigit 4 2 :=
  fun i => ⟨a i % 2, Nat.mod_lt _ (by decide)⟩

def binaryIncrement (a : GridIndex 4) : ℕ :=
  if binaryDigit a = (fun _ => 0) then 1 else 0

def binaryAncestor : ℕ → GridIndex 4 → GridIndex 4
  | 0,a => a
  | k+1,a => binaryAncestor k (binaryParent a)

def binaryCount : ℕ → GridIndex 4 → ℕ
  | 0,_ => 0
  | k+1,a => binaryIncrement a + binaryCount k (binaryParent a)

def binaryZeroChild (a : GridIndex 4) : GridIndex 4 := fun i => 2 * a i

def binaryZeroDesc : ℕ → GridIndex 4 → GridIndex 4
  | 0,a => a
  | k+1,a => binaryZeroChild (binaryZeroDesc k a)

theorem NDS_binary_recompose (a : GridIndex 4) :
    switchCarrierCode ⟨binaryDigit a,binaryParent a⟩ = a := by
  funext i
  change 2 * (a i / 2) + a i % 2 = a i
  omega

theorem NDS_binary_zeroParent (a : GridIndex 4) :
    binaryParent (binaryZeroChild a) = a := by
  funext i
  change (2 * a i) / 2 = a i
  omega

theorem NDS_binary_zeroDigit (a : GridIndex 4) :
    binaryDigit (binaryZeroChild a) = fun _ => 0 := by
  funext i
  apply Fin.ext
  change (2 * a i) % 2 = 0
  omega

theorem NDS_binaryCount_le (m : ℕ) (a : GridIndex 4) :
    binaryCount m a ≤ m := by
  induction m generalizing a with
  | zero => simp [binaryCount]
  | succ m ih =>
    have h := ih (binaryParent a)
    simp only [binaryCount,binaryIncrement]
    split <;> omega

/-- Exact one-digit membership with the actual injective fiber code. -/
theorem NDS_delayLift_member_succ (n s : ℕ) (a : GridIndex 4) :
    a ∈ delayLift (n+1) s ↔
      binaryParent a ∈ delayLift n (s + binaryIncrement a) := by
  change a ∈ switchCarrier (k := 2)
      (fun b => delayLift n (s + if b = (fun _ => 0) then 1 else 0)) ↔ _
  constructor
  · intro ha
    rw [← NDS_binary_recompose a] at ha
    obtain ⟨p,hp,he⟩ := Finset.mem_image.mp ha
    have hh := NDS_switchCarrier_inj (d := 4) (k := 2) (by decide) he
    rw [hh] at hp
    exact (Finset.mem_sigma.mp hp).2
  · intro ha
    apply Finset.mem_image.mpr
    exact ⟨⟨binaryDigit a,binaryParent a⟩,
      Finset.mem_sigma.mpr ⟨Finset.mem_univ _,ha⟩,NDS_binary_recompose a⟩

/-- Dropping m binary-vector digits accumulates exactly their number
of zero digits. No auxiliary regularity or measure hypotheses. -/
theorem NDS_delayLift_ancestor_iff (n m s : ℕ) (a : GridIndex 4) :
    a ∈ delayLift (n+m) s ↔
      binaryAncestor m a ∈ delayLift n (s + binaryCount m a) := by
  induction m generalizing s a with
  | zero => simp [binaryAncestor,binaryCount]
  | succ m ih =>
    rw [Nat.add_succ,NDS_delayLift_member_succ,ih]
    simp only [binaryAncestor,binaryCount,Nat.add_assoc]

theorem NDS_delayLift_zeroChild_iff (n s : ℕ) (a : GridIndex 4) :
    binaryZeroChild a ∈ delayLift (n+1) s ↔ a ∈ delayLift n (s+1) := by
  rw [NDS_delayLift_member_succ,NDS_binary_zeroParent]
  simp [binaryIncrement,NDS_binary_zeroDigit]

theorem NDS_delayLift_zeroDesc_iff (n m s : ℕ) (a : GridIndex 4) :
    binaryZeroDesc m a ∈ delayLift (n+m) s ↔ a ∈ delayLift n (s+m) := by
  induction m generalizing s with
  | zero => simp [binaryZeroDesc]
  | succ m ih =>
    rw [binaryZeroDesc,Nat.add_succ,NDS_delayLift_zeroChild_iff,ih]
    have he : s+1+m = s+(m+1) := by omega
    rw [he]

/-- At the same resolution, states whose offsets differ by at least
four are disjoint, provided they lie within the verified 16-state chain. -/
theorem NDS_delayLift_shift_disjoint (n s t : ℕ)
    (hs : s+n ≤ 15) (ht : t+n ≤ 15) (hst : s+4 ≤ t) :
    Disjoint (delayLift n s) (delayLift n t) := by
  classical
  apply Finset.disjoint_left.mpr
  intro a ha hb
  have hc := NDS_binaryCount_le n a
  have ha' := (NDS_delayLift_ancestor_iff 0 n s a).mp (by simpa using ha)
  have hb' := (NDS_delayLift_ancestor_iff 0 n t a).mp (by simpa using hb)
  have hu : s+binaryCount n a < 16 := by omega
  have hv : t+binaryCount n a < 16 := by omega
  let i : Fin 16 := ⟨s+binaryCount n a,hu⟩
  let j : Fin 16 := ⟨t+binaryCount n a,hv⟩
  have ha'' : binaryAncestor n a ∈ delayChainState i := by
    simpa [delayLift,i,Nat.mod_eq_of_lt hu] using ha'
  have hb'' : binaryAncestor n a ∈ delayChainState j := by
    simpa [delayLift,j,Nat.mod_eq_of_lt hv] using hb'
  have hij : i.val+4 ≤ j.val := by dsimp [i,j]; omega
  exact Finset.disjoint_left.mp (NDS_delayChain_four_apart i j hij) ha'' hb''

/-- Every descendant of the designated four-zero hole is excluded
at all later depths available in this finite chain. -/
theorem NDS_delayLift_descendant_excluded (n s m : ℕ) (a c : GridIndex 4)
    (ha : a ∈ delayLift n s) (hdepth : s+(n+4+m) ≤ 15)
    (hc : c ∈ delayLift (n+4+m) s) :
    binaryAncestor m c ≠ binaryZeroDesc 4 a := by
  intro he
  have h := (NDS_delayLift_ancestor_iff (n+4) m s c).mp hc
  rw [he] at h
  have h' := (NDS_delayLift_zeroDesc_iff n 4 (s+binaryCount m c) a).mp h
  have hcount := NDS_binaryCount_le m c
  have hD := NDS_delayLift_shift_disjoint n s (s+binaryCount m c+4)
    (by omega) (by omega) (by omega)
  exact Finset.disjoint_left.mp hD ha h'

theorem NDS_binaryAncestor_div (m : ℕ) (a : GridIndex 4) (i : Fin 4) :
    binaryAncestor m a i = a i / 2^m := by
  induction m generalizing a with
  | zero => simp [binaryAncestor]
  | succ m ih =>
    rw [binaryAncestor,ih]
    change (a i / 2) / 2^m = a i / 2^(m+1)
    rw [Nat.div_div_eq_div_mul,pow_succ']

theorem NDS_binaryZeroDesc_eq (m : ℕ) (a : GridIndex 4) (i : Fin 4) :
    binaryZeroDesc m a i = 2^m * a i := by
  induction m with
  | zero => simp [binaryZeroDesc]
  | succ m ih =>
    rw [binaryZeroDesc]
    change 2 * binaryZeroDesc m a i = _
    rw [ih,pow_succ']
    ring

/-- The selected four-zero descendant is an actual contained grid cell. -/
theorem NDS_delayHole_refines (n : ℕ) (a : GridIndex 4) :
    gridRefines (delayModulus n) (delayModulus (n+4))
      a (binaryZeroDesc 4 a) := by
  have hmod : delayModulus (n+4) = 16*delayModulus n := by
    rw [NDS_delayModulus_eq,NDS_delayModulus_eq,pow_add]
    norm_num
    ring
  intro i
  have hi : binaryZeroDesc 4 a i = 16*a i := by
    rw [NDS_binaryZeroDesc_eq]
    norm_num
  rw [hmod,hi]
  constructor
  · exact le_of_eq (by ring)
  · calc
      (16*a i+1)*delayModulus n ≤ (16*a i+16)*delayModulus n :=
        Nat.mul_le_mul_right _ (by omega)
      _ = (a i+1)*(16*delayModulus n) := by ring

/-- Mismatch of exact mixed-radix ancestors gives genuine cell
separation in the integer grid geometry. -/
theorem NDS_delayAncestor_apart (n m : ℕ) (b c : GridIndex 4)
    (hne : binaryAncestor m c ≠ b) :
    gridApart (delayModulus (n+m)) (delayModulus n) c b := by
  have hmod : delayModulus (n+m) = 2^m * delayModulus n := by
    rw [NDS_delayModulus_eq,NDS_delayModulus_eq,pow_add]
    ring
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  rw [NDS_binaryAncestor_div] at hi
  have hk : 0 < 2^m := Nat.pow_pos (by decide)
  refine ⟨i,?_⟩
  rcases lt_or_gt_of_ne hi with hlt | hgt
  · left
    have hlt' := (Nat.div_lt_iff_lt_mul hk).mp hlt
    rw [hmod]
    calc
      (c i+1)*delayModulus n ≤ (b i*2^m)*delayModulus n :=
        Nat.mul_le_mul_right _ (by omega)
      _ = b i*(2^m*delayModulus n) := by ring
  · right
    have hh : b i+1 ≤ c i/2^m := by omega
    have hm := (Nat.le_div_iff_mul_le hk).mp hh
    rw [hmod]
    calc
      (b i+1)*(2^m*delayModulus n) = ((b i+1)*2^m)*delayModulus n := by ring
      _ ≤ c i*delayModulus n := Nat.mul_le_mul_right _ hm

/-- Actual spatial persistent hole, with four-stage deadline.
No claim beyond the finite 16-state chain. -/
theorem NDS_delayLift_spatial_hole (n s : ℕ) (a : GridIndex 4)
    (ha : a ∈ delayLift n s) :
    gridRefines (delayModulus n) (delayModulus (n+4)) a (binaryZeroDesc 4 a) ∧
    ∀ m : ℕ, s+(n+4+m) ≤ 15 → ∀ c ∈ delayLift (n+4+m) s,
      gridApart (delayModulus (n+4+m)) (delayModulus (n+4)) c (binaryZeroDesc 4 a) := by
  refine ⟨NDS_delayHole_refines n a,?_⟩
  intro m hm c hc
  exact NDS_delayAncestor_apart (n+4) m _ _
    (NDS_delayLift_descendant_excluded n s m a c ha hm hc)

#print axioms NDS_delayLift_member_succ
#print axioms NDS_delayLift_ancestor_iff
#print axioms NDS_delayLift_shift_disjoint
#print axioms NDS_delayLift_descendant_excluded
#print axioms NDS_delayHole_refines
#print axioms NDS_delayLift_spatial_hole

end NowhereDenseSpectralNative
