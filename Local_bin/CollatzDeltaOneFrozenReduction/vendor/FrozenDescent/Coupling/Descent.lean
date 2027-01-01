/- Adapted from Level.Descent.Coupling.Descent by Rahil Banthia, under Apache-2.0.
   Module path and local import prefix changed for isolated use. See vendor/NOTICE. -/
module

public import FrozenDescent.Coupling.Scale
public import FrozenDescent.Coupling.Recovery
public import FrozenDescent.Coupling.Steering
public import FrozenDescent.Coupling.Credit

/-!
# Paying for a complete merger at variable width

The loss per class is linear in a, our log-log scale. It can be
afforded after the simultaneous word selection in Merger.Reduction.
-/

@[expose] public section
namespace Fuse.Linear
open Finset

private noncomputable def work (L a : ℕ) (f : ℕ → ℝ) (A : SetP) (x : ℝ) :=
  weight f hld A + mass A x/(2^46*L) + 2^40*a*A.card

private theorem nonnegative {L a : ℕ} {f : ℕ → ℝ} (pf : Potential L a f)
    (A : SetP) (x : ℝ) : 0 ≤ work L a f A x := by
  have hw := (pf.nonneg _).trans (weight_bounds pf holding A).1
  have hm := mass_pos A x
  unfold work
  positivity

private lemma pick {p x y z : ℝ} (hp : 0.45 ≤ p) (hq : p ≤ 0.55)
    (h : p*x + (1-p)*y ≤ z) : x ≤ z ∨ y ≤ z := by
  by_contra! hh
  have h1 := mul_lt_mul_of_pos_left hh.1 (by linarith only [hp] : 0 < p)
  have h2 := mul_lt_mul_of_pos_left hh.2 (by linarith only [hq] : 0 < 1-p)
  linarith only [h,h1,h2]

private theorem drift {L a : ℕ} (s : Scale L a) {f : ℕ → ℝ} (pf : Potential L a f)
    {A : SetP} {x : ℝ} (hv : Valid A x) (hc : A.card ≤ 2^40*L)
    (hw : width A < cap L) (hc' : 2 ≤ A.card) (ht : ¬ Tied A) :
    ∃ b : ℕ, b < 2 ∧
      work L a f (push A b) (root x b) + 1/2 ≤ work L a f A x := by
  obtain ⟨p,hp,hq,hsc⟩ := steer_linear pf holding hw hc' ht
  have hm := mass_mean hv hp hq
  have hL : 0 < (L:ℝ) := by exact_mod_cast s.pos
  have hden : 0 < 2^46*(L:ℝ) := by positivity
  have h0 : ((push A 0).card : ℝ) ≤ A.card := by exact_mod_cast push_card A 0
  have h1 : ((push A 1).card : ℝ) ≤ A.card := by exact_mod_cast push_card A 1
  have hc0 := mul_le_mul_of_nonneg_left h0 (by linarith only [hp] : 0 ≤ p)
  have hc1 := mul_le_mul_of_nonneg_left h1 (by linarith only [hq] : 0 ≤ 1-p)
  have hca : p*(push A 0).card+(1-p)*(push A 1).card ≤ (A.card:ℝ) := by
    linarith only [hc0,hc1]
  have hcb := mul_le_mul_of_nonneg_left hca (by positivity : 0 ≤ 2^40*(a:ℝ))
  have hc2 : (A.card:ℝ) ≤ 2^40*L := by exact_mod_cast hc
  have hass : p*mass (push A 0) (root x 0)+(1-p)*mass (push A 1) (root x 1) ≤
      mass A x + 1/2*(2^46*L) := by
    linarith only [hm,hc2,mass_pos A x,hL]
  have hnorm := div_le_div_of_nonneg_right hass hden.le
  rw [add_div,add_div, mul_div_cancel_right₀ _ hden.ne'] at hnorm
  have hd : p*(work L a f (push A 0) (root x 0)+1/2) +
      (1-p)*(work L a f (push A 1) (root x 1)+1/2) ≤ work L a f A x := by
    unfold work
    simp only [div_eq_mul_inv] at hnorm ⊢
    linarith only [hsc,hnorm,hcb]
  exact (pick hp hq hd).elim (fun h => ⟨0,by decide,h⟩) (fun h => ⟨1,by decide,h⟩)

private theorem deletion {L a : ℕ} (s : Scale L a) {f : ℕ → ℝ} (pf : Potential L a f)
    {A : SetP} {x : ℝ} (hv : Valid A x) (hc : A.card ≤ 2^40*L)
    (hw : width A ≤ 2^98*L) (he : work L a f A x ≤ 2^96*L) (ht : Tied A) :
    ∃ B y n, 0 < n ∧ Flight A x n B y ∧ 2*work L a f B y + n ≤ 2*work L a f A x := by
  have hw₀ := (pf.nonneg _).trans (weight_bounds pf holding A).1
  have hL : 0 < (L : ℝ) := by exact_mod_cast s.pos
  have ha : 1 ≤ (a : ℝ) := by exact_mod_cast s.one
  have hden : 0 < 2^46*(L:ℝ) := by positivity
  have hmu : mass A x ≤ 2^(1200*a) := by
    apply mass_budget s
    unfold work at he
    linarith only [he,hw₀,show 0 ≤ 2^40*(a:ℝ)*A.card by positivity]
  obtain ⟨P,u,m,hm,hf,hlt⟩ := clear_equal s hv hmu ht
  obtain ⟨B,z,hg,_,hs'⟩ := deep_cool s hv hc hmu hm hf
  have hfg := hf.trans hg
  let n := m+2^23*a
  have hn : n ≤ 2^24*a := by unfold n; omega
  have hn' : (n:ℝ) ≤ 2^24*a := by exact_mod_cast hn
  have hb : width B ≤ width A + n := hfg.basic.2.2
  have haL := s.le
  have hwa : width A ≤ cap L := by unfold cap; omega
  have hwb : width B ≤ cap L := by unfold cap; omega
  have hstep := pf.inc _ _ _ hwa hwb hb
  have hfee : (fee (width B):ℝ) ≤ 1024*a := by exact_mod_cast fee_cap s hwb
  have hb' := (weight_bounds pf holding B).2
  have ha' := (weight_bounds pf holding A).1
  have hsc : weight f hld B ≤ weight f hld A + 2^38*a := by
    linarith only [hstep,hfee,hb',ha',hn',ha]
  have hc' : (B.card:ℝ)+1 ≤ A.card := by
    exact_mod_cast (by have := hg.basic.1; omega : B.card + 1 ≤ A.card)
  have hr := mul_le_mul_of_nonneg_left hc' (by positivity : 0 ≤ 2^40*(a:ℝ))
  have hsB : mass B z/(2^46*L) ≤ 16 := by
    rw [div_le_iff₀ hden]
    linarith only [hs']
  have hsA := div_nonneg (mass_pos A x) hden.le
  refine ⟨B,z,n,by unfold n; have := s.one; omega,hfg,?_⟩
  unfold work
  linarith only [hsA,hsB,hr,hn',hsc,ha]

private theorem spend {L a : ℕ} (s : Scale L a) {f : ℕ → ℝ} (pf : Potential L a f)
    {A : SetP} {x : ℝ} (hv : Valid A x) (hc : A.card ≤ 2^40*L)
    (hw : width A ≤ 2^98*L) (he : work L a f A x ≤ 2^96*L) (hc' : 2 ≤ A.card) :
    ∃ B y n, 0 < n ∧ Flight A x n B y ∧ 2*work L a f B y + n ≤ 2*work L a f A x := by
  by_cases ht : Tied A
  · exact deletion s pf hv hc hw he ht
  have hl := s.pos
  have hw' : width A < cap L := by unfold cap; omega
  obtain ⟨b,hb,h⟩ := drift s pf hv hc hw' hc' ht
  exact ⟨_,_,1,by decide,.one A x hb,by push_cast; linarith only [h]⟩

private theorem finish {L a : ℕ} (s : Scale L a) {f : ℕ→ℝ} (pf : Potential L a f)
    {N : ℕ} (hN : N ≤ 2^96*L) {A : SetP} {x : ℝ}
    (hv : Valid A x) (hc : A.card ≤ 2^40*L) (hne : A.Nonempty)
    (hw : width A + N ≤ 2^98*L) (he : 2*work L a f A x ≤ N) :
    ∃ B z n, n ≤ N ∧ Flight A x n B z ∧ B.card = 1 := by
  induction N using Nat.strong_induction_on generalizing A x with
  | h N ih =>
    by_cases hh : A.card = 1
    · exact ⟨A,x,0,Nat.zero_le _,.nil _ _,hh⟩
    have hc' : 2 ≤ A.card := by have := card_pos.mpr hne; omega
    have hN' : (N:ℝ) ≤ 2^96*L := by exact_mod_cast hN
    have he' : work L a f A x ≤ 2^96*L := by linarith only [he,hN',Nat.cast_nonneg (α:=ℝ) N]
    obtain ⟨P,u,m,hm,hf,hpay⟩ := spend s pf hv hc (by omega) he' hc'
    have hle' : (m:ℝ) ≤ N := by linarith only [he,hpay,nonnegative pf P u]
    have hle : m ≤ N := by exact_mod_cast hle'
    have he'' : 2*work L a f P u ≤ (↑(N-m):ℝ) := by
      rw [Nat.cast_sub hle]
      linarith only [he,hpay]
    have hw' := hf.basic.2.2
    obtain ⟨B,z,n,hn,hg,hcard⟩ := ih (N-m) (by omega) (by omega)
      (estimates.along hf hv).1 (hf.basic.1.trans hc) (hf.basic.2.1 hne) (by omega) he''
    exact ⟨B,z,m+n,by omega,hf.trans hg,hcard⟩

theorem finish_thin {L a : ℕ} (s : Scale L a) {f : ℕ → ℝ} (pf : Potential L a f)
    {A : SetP} {x : ℝ} (hne : A.Nonempty) (h : Thin L a A x) :
    ∃ B z n, n ≤ 2^96*L ∧ Flight A x n B z ∧ B.card = 1 := by
  obtain ⟨hv,hc,hk,hw,hm⟩ := h
  have ha : (a:ℝ) ≤ L := by exact_mod_cast s.le
  have hl : 1 ≤ (L:ℝ) := by exact_mod_cast s.pos
  have hl' : 0 < (L:ℝ) := by linarith
  have hden : 0 < 2^46*(L:ℝ) := by positivity
  have hw' : width A ≤ cap L := by unfold cap; omega
  have hfee : (fee (width A):ℝ) ≤ 1024*a := by exact_mod_cast fee_cap s hw'
  have hsc := (weight_bounds pf holding A).2
  have hinc := pf.inc 0 (width A) (512*L) (Nat.zero_le _) hw' (by omega)
  rw [pf.zero] at hinc
  push_cast at hinc
  have hcard : (A.card:ℝ)*a ≤ 2^52*L := by exact_mod_cast hk
  have hs : mass A x / (2^46*L) ≤ 16 := by
    rw [div_le_iff₀ hden]
    linarith only [hm]
  have he : 2*work L a f A x ≤ (↑(2^96*L:ℕ):ℝ) := by
    unfold work
    push_cast
    linarith only [hfee,hsc,hinc,ha,hl,hs,hcard]
  exact finish s pf le_rfl hv hc hne (by omega) he

end Fuse.Linear
end
