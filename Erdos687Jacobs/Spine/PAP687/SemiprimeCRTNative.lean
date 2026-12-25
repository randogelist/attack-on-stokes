import Mathlib.Data.ZMod.QuotientRing
import Spine.PAP687.SemiprimeCRTAdapter

/-!
PAP-687 prelean: derive the semiprime joint-divisibility
certificate from the native ZMod Chinese remainder equivalence.

The two adversarial local centers remain distinct. The combined
integer center is the canonical natural representative of the
CRT residue.
-/

noncomputable section

namespace Erdos687Jacobs.Spine.PAP687

/-- Native CRT data for two distinct prime moduli and two local
adversarial centers. -/
structure NativeSemiprimeCRTData (p q : ℕ) where
  pPrime : Nat.Prime p
  qPrime : Nat.Prime q
  distinct : p ≠ q
  coprime : Nat.Coprime p q
  centerP : ℤ
  centerQ : ℤ
  crtCenter : ZMod (p * q)
  localP :
    (ZMod.chineseRemainder coprime crtCenter).1 =
      (centerP : ZMod p)
  localQ :
    (ZMod.chineseRemainder coprime crtCenter).2 =
      (centerQ : ZMod q)

/-- Canonical integer representative of the combined CRT center. -/
def nativeCRTIntegerCenter
    {p q : ℕ} (C : NativeSemiprimeCRTData p q) : ℤ :=
  C.crtCenter.val

/-- The canonical integer representative maps back to the CRT
residue. -/
theorem nativeCRTIntegerCenter_cast
    {p q : ℕ} (C : NativeSemiprimeCRTData p q) :
    (nativeCRTIntegerCenter C : ZMod (p * q)) = C.crtCenter := by
  exact ZMod.natCast_zmod_val C.crtCenter

/-- Native CRT derives the joint divisibility equivalence for
the two distinct local adversarial centers. -/
theorem nativeSemiprime_joint_dvd
    {p q : ℕ} (C : NativeSemiprimeCRTData p q) (n : ℤ) :
    ((p : ℤ) ∣ n - C.centerP ∧
      (q : ℤ) ∣ n - C.centerQ) ↔
      ((p * q : ℤ) ∣ n - nativeCRTIntegerCenter C) := by
  constructor
  · rintro ⟨hp, hq⟩
    have hpz :
        ((n - C.centerP : ℤ) : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hp
    have hqz :
        ((n - C.centerQ : ℤ) : ZMod q) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hq
    have hlocalP : (n : ZMod p) = (C.centerP : ZMod p) := by
      exact sub_eq_zero.mp (by simpa using hpz)
    have hlocalQ : (n : ZMod q) = (C.centerQ : ZMod q) := by
      exact sub_eq_zero.mp (by simpa using hqz)
    have hcrt :
        ZMod.chineseRemainder C.coprime (n : ZMod (p * q)) =
          ZMod.chineseRemainder C.coprime C.crtCenter := by
      apply Prod.ext
      · simpa [C.localP] using hlocalP
      · simpa [C.localQ] using hlocalQ
    have hglobal :
        (n : ZMod (p * q)) = C.crtCenter :=
      (ZMod.chineseRemainder C.coprime).injective hcrt
    have hzero :
        ((n - nativeCRTIntegerCenter C : ℤ) : ZMod (p * q)) = 0 := by
      rw [Int.cast_sub, hglobal, nativeCRTIntegerCenter_cast, sub_self]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hzero
  · intro h
    constructor
    · apply dvd_trans h
      exact dvd_mul_right p q
    · apply dvd_trans h
      exact dvd_mul_left q p


/-- Build the earlier semiprime packet structure from native CRT
data. Its joint-divisibility field is now derived, not assumed. -/
def NativeSemiprimeCRTData.toSemiprimeCRTData
    {p q : ℕ} (C : NativeSemiprimeCRTData p q) :
    SemiprimeCRTData p q where
  p_prime := C.pPrime
  q_prime := C.qPrime
  distinct := C.distinct
  coprime := C.coprime
  center := nativeCRTIntegerCenter C
  centerP := C.centerP
  centerQ := C.centerQ
  joint_dvd_center := nativeSemiprime_joint_dvd C
  residueP := (ZMod.chineseRemainder C.coprime C.crtCenter).1
  residueQ := (ZMod.chineseRemainder C.coprime C.crtCenter).2
  center_mod_p := by
    have h := congrArg (ZMod.chineseRemainder C.coprime)
      (nativeCRTIntegerCenter_cast C)
    exact (congrArg Prod.fst h).trans C.localP
  center_mod_q := by
    have h := congrArg (ZMod.chineseRemainder C.coprime)
      (nativeCRTIntegerCenter_cast C)
    exact (congrArg Prod.snd h).trans C.localQ
  centerP_mod_p := C.localP
  centerQ_mod_q := C.localQ

end Erdos687Jacobs.Spine.PAP687
