/- Adapted from Level.Descent.Coupling.Recovery by Rahil Banthia, under Apache-2.0.
   Module path and local import prefix changed for isolated use. See vendor/NOTICE. -/
module

public import FrozenDescent.Coupling.Parameters
import all FrozenDescent.Coupling.Compression

/-!
# Compression and recovery at variable scales

Packing controls the mass during the initial compression. After a forced
word, the surviving cardinality supplies a uniform bound on the additive
error. Every 256 recovery bits absorb three bits of mass growth.
-/

namespace Fuse.Linear

open Finset

/-- The initial compression takes 256 bits per bit of the block length. -/
public theorem start {L D : ℕ} (hL : 0 < L) (hD : 0 < D) (hd : D ≤ 2^L) :
    ∃ A x, Flight (initial D) 0 (256*L) A x ∧ Valid A x ∧ A.Nonempty ∧
      Levels A (256*L) ∧ A.card ≤ 2^40*L ∧ mass A x ≤ 2^50*L := by
  obtain ⟨hv,hq,hs⟩ := initial_control D
  have hq' : Levels (initial D) 0 := fun p hp => (hq p hp).le
  have h₁ : (1:ℝ) ≤ L := by exact_mod_cast hL
  have hd' : (D:ℝ) ≤ 2^L := by exact_mod_cast hd
  have hs' : mass (initial D) 0 ≤ (2:ℝ)^(3*L) := by
    apply hs.trans
    apply (mul_self_le_mul_self (by positivity) hd').trans
    rw [← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  obtain ⟨A,x,hf,hv',hm⟩ := estimates.drive hv (256*L) (C := 2^29*L) (by positivity) (by
    intro n B z hn hh hval
    have hi := estimates.pack hval (hh.level hq')
    have hn' : ((0+n+1:ℕ):ℝ) ≤ 256*L := by exact_mod_cast (by omega : 0+n+1 ≤ 256*L)
    linarith only [hi,hn',mass_pos B z])
  have hn : (initial D).Nonempty :=
    ⟨(0,0),mem_image.mpr ⟨0,mem_range.mpr hD,rfl⟩⟩
  have hm' : mass A x ≤ 2^36*L := by
    have hu := (mul_le_mul_of_nonneg_left hs'
      (by positivity : 0 ≤ (0.99:ℝ)^(256*L))).trans (decay L)
    linarith only [hm,hu,h₁]
  have hall := hf.level hq'
  rw [zero_add] at hall
  have hc := estimates.pack hv' hall
  have hc' : (A.card:ℝ) ≤ 2^40*L := by
    push_cast at hc
    linarith only [hc,hm',h₁]
  exact ⟨A,x,hf,hv',hf.basic.2.1 hn,hall,by exact_mod_cast hc',by linarith only [hm',h₁]⟩

/-- A forced word of m bits increases mass plus cardinality by at most
a factor of 2^m. The extra bit in the budget covers the cardinality. -/
private theorem recover {L p m j : ℕ} {A B : SetP} {x y : ℝ}
    (hv : Valid A x) (hc : A.card ≤ 2^40*L) (hm : mass A x ≤ 2^p*L)
    (hp : 40 ≤ p) (hbudget : m+p+1 ≤ 3*j) (hf : Flight A x m B y) :
    ∃ C z, Flight B y (256*j) C z ∧ Valid C z ∧ mass C z ≤ 2^50*L := by
  obtain ⟨hb,halong⟩ := estimates.along hf hv
  have hcard : (A.card:ℝ) ≤ 2^p*L := by
    have hc' : (A.card:ℝ) ≤ 2^40*L := by exact_mod_cast hc
    exact hc'.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) hp) (by positivity))
  have hsum : mass A x + A.card ≤ 2^(p+1)*L := by
    rw [pow_succ]
    linarith only [hm,hcard]
  have hmass : mass B y ≤ 2^(3*j)*L := by
    refine (le_add_of_nonneg_right (Nat.cast_nonneg B.card)).trans (halong.trans ?_)
    apply (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ (2:ℝ)^m)).trans
    rw [← mul_assoc,← pow_add]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
  obtain ⟨C,z,hg,hv',hs⟩ := estimates.drive hb (256*j) (C := 2^40*L) (by positivity) (by
    intro n P u _ hh _
    have hc' : (P.card:ℝ) ≤ 2^40*L := by exact_mod_cast hh.basic.1.trans (hf.basic.1.trans hc)
    linarith only [hc',mass_pos P u])
  have hu : (0.99:ℝ)^(256*j) * mass B y ≤ L := by
    apply (mul_le_mul_of_nonneg_left hmass (by positivity : 0 ≤ (0.99:ℝ)^(256*j))).trans
    rw [← mul_assoc]
    exact mul_le_of_le_one_left (by positivity) (decay j)
  exact ⟨C,z,hg,hv',by linarith only [hu,hs,Nat.cast_nonneg (α := ℝ) L]⟩

/-- Restore the mass bound after forcing a common word in a count bin. -/
public theorem cool {L a : ℕ} (s : Scale L a) {A B : SetP} {x y : ℝ}
    (hv : Valid A x) (hc : A.card ≤ 2^40*L) (hm : mass A x ≤ 2^50*L)
    (hf : Flight A x (128*a) B y) :
    ∃ C z, Flight B y (2^16*a) C z ∧ Valid C z ∧ mass C z ≤ 2^50*L := by
  rw [show 2^16*a = 256*(256*a) by omega]
  exact recover hv hc hm (by decide) (by have := s.one; omega) hf

/-- Restore the same bound after a forced merger of two tied particles. -/
public theorem deep_cool {L a : ℕ} (s : Scale L a) {A B : SetP} {x y : ℝ} {m : ℕ}
    (hv : Valid A x) (hc : A.card ≤ 2^40*L) (hm : mass A x ≤ 2^(1200*a))
    (hn : m ≤ 2^15*a) (hf : Flight A x m B y) :
    ∃ C z, Flight B y (2^23*a) C z ∧ Valid C z ∧ mass C z ≤ 2^50*L := by
  have h₁ : (1:ℝ) ≤ L := by exact_mod_cast s.pos
  have hm' : mass A x ≤ 2^(1200*a)*L :=
    hm.trans (le_mul_of_one_le_right (by positivity) h₁)
  have ha := s.one
  rw [show 2^23*a = 256*(2^15*a) by omega]
  exact recover hv hc hm' (by omega) (by omega) hf

end Fuse.Linear
