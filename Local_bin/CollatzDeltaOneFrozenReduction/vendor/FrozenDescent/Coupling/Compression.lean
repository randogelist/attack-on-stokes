/- Adapted from Level.Descent.Coupling.Compression by Rahil Banthia, under Apache-2.0.
   Module path and local import prefix changed for isolated use. See vendor/NOTICE. -/
module

public import FrozenDescent.Coupling.Particles

/-!
# Contraction and initial compression

At each count the affine corrections of distinct particles are spaced
by one. There are few particles with small correction, and the sum of
square roots controls the rest. This permits the first compression by
an average over just the two possible next digits.
-/

@[expose] public section

namespace Fuse
open Finset

structure Bounds : Prop where
  valid : ∀ {A : SetP} {a : ℝ}, Valid A a → ∀ b : ℕ, Valid (push A b) (root a b)
  step : ∀ {A : SetP} {a : ℝ}, Valid A a → ∀ b : ℕ,
    mass (push A b) (root a b) ≤ 2*mass A a + A.card
  fair : ∀ {A : SetP} {a : ℝ}, Valid A a →
    (mass (push A 0) (root a 0) + mass (push A 1) (root a 1))/2 ≤
      0.967*mass A a + A.card
  pack : ∀ {A : SetP} {a : ℝ}, Valid A a → ∀ {m : ℕ}, (∀ p ∈ A, p.1 ≤ m) →
    (A.card:ℝ) ≤ mass A a / 1024 + 2^21 * (m+1:ℕ)

theorem mass_pos (A : SetP) (a : ℝ) : 0 ≤ mass A a :=
  sum_nonneg fun _ _ => Real.sqrt_nonneg _

theorem Bounds.along (b : Bounds) {A B : SetP} {a z : ℝ} {n : ℕ}
    (hf : Flight A a n B z) (hv : Valid A a) :
    Valid B z ∧ mass B z + B.card ≤ (2:ℝ)^n*(mass A a + A.card) := by
  induction hf with
  | nil => exact ⟨hv,by simp⟩
  | @cons A B a z d n hd _ ih =>
    obtain ⟨h1,h2⟩ := ih (b.valid hv d)
    refine ⟨h1,h2.trans ?_⟩
    rw [pow_succ,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hc : ((push A d).card:ℝ) ≤ A.card := by exact_mod_cast push_card A d
    linarith only [hc,b.step hv d]

theorem Flight.level {A B : SetP} {a z : ℝ} {n m : ℕ}
    (h : Flight A a n B z) (hA : ∀ p ∈ A, p.1 ≤ m) : ∀ p ∈ B, p.1 ≤ m+n := by
  induction h generalizing m with
  | nil => simpa using hA
  | @cons A B a z d n hd _ ih =>
    have hh : ∀ p ∈ push A d, p.1 ≤ m+1 := by
      intro p hp
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
      have := hA x hx
      rw [adv_level]
      omega
    rw [show m+(n+1)=m+1+n by omega]
    exact ih hh

private theorem decay (j : ℕ) :
    (0.99:ℝ)^(256*j) * 2^(3*j) ≤ 1 := by
  have hh : (0.99:ℝ)^256 * 2^3 ≤ 1 := by norm_num
  rw [pow_mul,pow_mul,← mul_pow]
  exact pow_le_one₀ (by positivity) hh

private theorem Bounds.drive (b : Bounds) {A : SetP} {a : ℝ} (hv : Valid A a)
    (N : ℕ) {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ {n : ℕ} {B : SetP} {z : ℝ}, n < N → Flight A a n B z → Valid B z →
      (B.card:ℝ) ≤ 0.02*mass B z + C) :
    ∃ B z, Flight A a N B z ∧ Valid B z ∧
      mass B z ≤ (0.99:ℝ)^N * mass A a + 100*C := by
  suffices hall : ∀ n ≤ N, ∃ B z, Flight A a n B z ∧ Valid B z ∧
      mass B z ≤ (0.99:ℝ)^n * mass A a + 100*C from hall N le_rfl
  intro n hn
  induction n with
  | zero =>
    exact ⟨A,a,.nil _ _,hv,by rw [pow_zero,one_mul]; linarith⟩
  | succ n ih =>
    obtain ⟨B,z,hf,hv',hs⟩ := ih (by omega)
    have hf' := b.fair hv'
    have hb := h hn hf hv'
    have hp := mass_pos B z
    have hex : ∃ d : ℕ, d < 2 ∧
        mass (push B d) (root z d) ≤ 0.99*mass B z + C := by
      rcases le_total (mass (push B 0) (root z 0)) (mass (push B 1) (root z 1)) with h0|h1
      · exact ⟨0,by decide,by linarith⟩
      · exact ⟨1,by decide,by linarith⟩
    obtain ⟨d,hd,hm⟩ := hex
    refine ⟨_,_,hf.trans (.one B z hd),b.valid hv' d,?_⟩
    rw [pow_succ]
    linarith only [hs,hm]

private theorem initial_control (D : ℕ) :
    Valid (initial D) 0 ∧ (∀ p ∈ initial D, p.1 = 0) ∧
      mass (initial D) 0 ≤ (D:ℝ)*D := by
  have h : ∀ p ∈ initial D, p.1=0 ∧ p.2<D := by
    intro p hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    exact ⟨rfl,mem_range.mp hi⟩
  refine ⟨fun p _ => by simp [v],fun p hp => (h p hp).1,?_⟩
  have hc : (initial D).card ≤ D := by
    exact card_image_le.trans (card_range D).le
  calc
    mass (initial D) 0 ≤ ∑ _p ∈ initial D, (D:ℝ) := by
      apply sum_le_sum
      intro p hp
      have hd : (p.2:ℝ)+1 ≤ D := by exact_mod_cast (h p hp).2
      simp only [v,mul_zero,sub_zero]
      apply (Real.sqrt_le_iff).mpr
      exact ⟨by positivity,by nlinarith⟩
    _ = (initial D).card * (D:ℝ) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)

end Fuse
end
