import CollatzDeltaOne.PrimeTransfer.Prices.Warmup

/-!
Advance by a quarter order. The residual words satisfy two bounds,
one from the previous order and one from strong induction on the word
length. Use the smaller of the two, and choose the spacing with the
integer square root of the available middle length.
-/
noncomputable section
namespace CollatzDeltaOne.Positive.Windows.Refined
namespace Paired
open CollatzDeltaOne.Positive.Trimmed.Optimized.Cross
open CollatzDeltaOne.Positive.Trimmed.Optimized
open Filter Topology
open CollatzDeltaOne.Positive.TowardOne.Fan
open CollatzDeltaOne.Positive.TowardOne
open Finset CollatzUniformPrefixBound CollatzUniformPrefixBound.Carry
open CollatzDeltaOne.Positive.TowardOne.Window
open scoped Classical Real
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4000
open CollatzDeltaOne.Positive.Effective


open Dyadic (model block total_card)

open Eighth
open Adaptive (typical tail_charge shallow short)
open Dyadic (keys approx block_le coeff_block)

private theorem regular {k i h j p d : ℕ} {z : Res h} {C M : ℝ} (t : ℕ)
    (ih : ∀ q ≤ p+d, (root ((i:ℝ)+1))^k * coeff h z t (i-q) (j+q) ≤ M*C) :
    (root ((i:ℝ)+1))^k * (coeff h z (t+d) (i-p) (j+p) * 2^d) ≤
      (M*C) * ∑ q ∈ range (d+1), ‖block h (z*3^(j+p)*2^t) d q‖ := by
  refine (mul_le_mul_of_nonneg_left (coeff_block h z t (i-p) (j+p) d)
    (pow_nonneg (root_nonneg _) _)).trans ?_
  rw [mul_sum, mul_sum]
  refine sum_le_sum ?_
  intro q hq
  have hq' := mem_range.mp hq
  rw [mul_left_comm, Nat.sub_sub, Nat.add_assoc, mul_comm (M*C)]
  exact mul_le_mul_of_nonneg_left (ih (p+q) (by omega)) (norm_nonneg _)

private theorem deep {k i h j l g r : ℕ} {z : Res h} {C M : ℝ}
    (t : ℕ) (s : ℤ)
    (hi : 2^27 ≤ i) (hij : i+j=h) (hl : i/2048 ≤ l)
    (hu : l+1 ≤ i) (hf : (2*r)^2+2 ≤ 4*(l+1))
    (hr : 0 < r) (hsr : 2*r ≤ 2^(2*g-3))
    (hg : 2 ≤ g) (htop : 2*g ≤ 70) (hC : 1 ≤ C)
    (hM : 0 < M) (hmax : M ≤ 5^8)
    (hd : 3*M^2*(binSpan (2*g):ℝ)^2 ≤ 16*(r:ℝ)*(989/1000)^2*2^(2*g))
    (hb : red z (t+2*g+2*(l+1)) j (fun _ => 0) 0 = 4^l*s)
    (hs : ¬ (4:ℤ) ∣ s)
    (hA : (root ((i:ℝ)+1))^k ≤ ((i:ℝ)+1)^8)
    (ih : ∀ q ≤ l+1+i/384+2*g, (root ((i:ℝ)+1))^k * coeff h z t (i-q) (j+q) ≤ M*C) :
    (root ((i:ℝ)+1))^k * coeff h z (t+2*g+2*(l+1)) i j ≤ C := by
  let L := l+1
  let A := (root ((i:ℝ)+1))^k
  let W := fun p => ((CollatzUniformPrefixBound.slice (2*L) p).card:ℝ)
  let F := fun p => A * (coeff h z (t+2*g) (i-p) (j+p) * (2:ℝ)^(2*g))
  let G := typical i L
  let I := range (2*L+1)
  let S := I.filter G
  let T := I.filter (fun p => ¬ G p)
  let U := fun p => z*3^(j+p)*2^t
  have hA0 : 0 ≤ A := pow_nonneg (root_nonneg _) _
  have hC0 : 0 ≤ C := by linarith
  obtain ⟨v,hv,hx,hgap⟩ := keys z t s hg hij (by omega) hb hs
  obtain ⟨hstep,hne⟩ := Adaptive.orbit (j := j) hg hs v U hv
  have hgood : (∑ p ∈ S, W p * F p) ≤ C * ((99/100)*2^(2*L)*2^(2*g)) := by
    have hav := average hg hr hsr hf hM hmax hd S (filter_subset _ _) U
      (fun p => (v p : ZMod (2^(2*g)))) hstep hne hgap (by
        intro p hp q
        obtain ⟨hp',hp''⟩ := (show typical i L p from (mem_filter.mp hp).2)
        exact approx (U p) (3^j*(s*3^p)) (v p) (hv p) (hx p (by omega)) htop q)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hav hC0)
    rw [mul_sum, mul_sum]
    apply sum_le_sum
    intro p hp
    obtain ⟨hp',hp''⟩ := (show typical i L p from (mem_filter.mp hp).2)
    have hr : F p ≤ (M*C) * ∑ q ∈ range (2*g+1), ‖block h (U p) (2*g) q‖ :=
      regular (p := p) (d := 2*g) (z := z) (i := i) (j := j) t (fun a ha => ih a (by omega))
    exact (mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α := ℝ) (CollatzUniformPrefixBound.slice (2*L) p).card : 0 ≤ W p)).trans_eq (by ring)
  have hbad : (∑ p ∈ T, W p * F p) ≤ C * ((1/100)*2^(2*L)*2^(2*g)) := by
    have ht : A * (∑ p ∈ T, W p) ≤ (1/100)*2^(2*L) :=
      tail_charge (l := L) hi (by omega) (by omega) hA T (filter_subset _ _) (fun p hp =>
        (mem_filter.mp hp).2)
    refine le_trans ?_ (le_mul_of_one_le_left (by positivity) hC)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ht (by positivity : (0:ℝ) ≤ 2^(2*g)))
    rw [mul_sum, sum_mul]
    apply sum_le_sum
    intro p _
    have hh : F p ≤ A * (1*2^(2*g)) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (coeff_le_one h z (t+2*g) (i-p) (j+p)) (by positivity)) hA0
    exact (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) (CollatzUniformPrefixBound.slice (2*L) p).card : 0 ≤ W p)).trans_eq (by ring)
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (2:ℝ)^(2*L))
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left (coeff_block h z (t+2*g) i j (2*L)) hA0).trans ?_
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (2:ℝ)^(2*g))
  calc
    _ ≤ ∑ p ∈ I, W p * F p := by
      rw [mul_sum, sum_mul]
      refine sum_le_sum ?_
      intro p _
      rw [mul_left_comm, mul_assoc]
      refine (mul_le_mul_of_nonneg_right (block_le _ _ _ _)
        (mul_nonneg (mul_nonneg hA0 (coeff_nonneg _ _ _ _ _)) (by positivity))).trans_eq ?_
      unfold W F
      ring
    _ ≤ _ := by
      rw [← sum_filter_add_sum_filter_not I G (fun p => W p * F p)]
      exact (add_le_add hgood hbad).trans_eq (by ring)

private theorem moment_scale {e p : ℕ} (h : 8*e ≤ p) : (2:ℝ)^e ≤ (root 2)^p := by
  apply (pow_le_pow_iff_left₀ (by positivity) (pow_nonneg (root_nonneg _) _)
    (by decide : (8:ℕ) ≠ 0)).mp
  rw [eighth_pow (by norm_num), ← pow_mul, Nat.mul_comm e 8]
  exact pow_le_pow_right₀ (by norm_num) h

private theorem dominate {k r : ℕ} (i : ℕ) (hrk : k ≤ 8*r) :
    (root ((i:ℝ)+1))^k ≤ ((i:ℝ)+1)^r := by
  have h1 : 1 ≤ root ((i:ℝ)+1) := by
    apply (pow_le_pow_iff_left₀ zero_le_one (root_nonneg _) (by decide : (8:ℕ) ≠ 0)).mp
    rw [one_pow, root_eight (by positivity)]
    simp
  refine (pow_le_pow_right₀ h1 hrk).trans_eq ?_
  rw [pow_mul, root_eight (by positivity)]

private theorem below {m n : ℕ} (h : m*m ≤ n) : m ≤ Nat.sqrt n := by
  by_contra! hlt
  have hh : (Nat.sqrt n).succ ≤ m := hlt
  exact (not_le_of_gt (Nat.lt_succ_sqrt n)) ((Nat.mul_le_mul hh hh).trans h)

private theorem round_room {m l : ℕ} (h : m*m ≤ l) :
    (m:ℝ)^2 * ((l:ℝ)+1) ≤ ((m:ℝ)+1)^2 * (Nat.sqrt l : ℝ)^2 := by
  have hl : (l:ℝ)+1 ≤ ((Nat.sqrt l:ℝ)+1)^2 := by
    exact_mod_cast (show l+1 ≤ (Nat.sqrt l + 1)^2 from Nat.lt_succ_sqrt' l)
  have hm : (m:ℝ) ≤ Nat.sqrt l := Nat.cast_le.mpr (below h)
  refine (mul_le_mul_of_nonneg_left hl (sq_nonneg _)).trans ?_
  rw [← mul_pow, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by linarith only [hm]) 2

def Rate (k e g : ℕ) (R U : ℝ) : Prop :=
  0 < R ∧ 0 < U ∧ R^(k+2) ≤ ((5:ℝ)^8)^8 ∧
  (3*(binSpan (2*g):ℝ)^2)^4 * R^(k+2) ≤
    (16*(989/1000)^2*2^(2*g):ℝ)^4 * ((2:ℝ)^(2*g-4))^4 ∧
  (3*(binSpan (2*g):ℝ)^2)^4 * R^k * U^2 ≤
    (16*(989/1000)^2*2^(2*g):ℝ)^4 * 2^e

private theorem radius {k e g l i : ℕ} {R U : ℝ} (hg : 2 ≤ g) (hl : 1 ≤ l)
    (hu : (i:ℝ)+1 ≤ U*(Nat.sqrt l:ℝ)^2) (hr : Rate k e g R U) :
    ∃ (r : ℕ) (M : ℝ), 0 < r ∧ 2*r ≤ 2^(2*g-3) ∧ (2*r)^2+2 ≤ 4*(l+1) ∧
      0 < M ∧ M ≤ 5^8 ∧
      3*M^2*(binSpan (2*g):ℝ)^2 ≤ 16*(r:ℝ)*(989/1000)^2*2^(2*g) ∧
      (M^8 = R^(k+2) ∨ M^8 * 2^e = R^k * ((i:ℝ)+1)^2) := by
  obtain ⟨hR,hU,hmax,full,small⟩ := hr
  let r := min (Nat.sqrt l) (2^(2*g-4))
  let M := root (min (R^(k+2)) (R^k * ((i:ℝ)+1)^2 / 2^e))
  have hr₁ : r ≤ Nat.sqrt l := min_le_left _ _
  have hr₂ : r ≤ 2^(2*g-4) := min_le_right _ _
  have hm : M^8 = min (R^(k+2)) (R^k * ((i:ℝ)+1)^2 / 2^e) :=
    root_eight (le_min (by positivity) (by positivity))
  have hm₁ := hm.trans_le (min_le_left _ _)
  have hm₂ := hm.trans_le (min_le_right _ _)
  have hm₀ : 0 ≤ M := root_nonneg _
  have hM : 0 < M := by
    refine lt_of_le_of_ne hm₀ ?_
    intro h
    have hh : 0 < M^8 := by rw [hm]; exact lt_min (by positivity) (by positivity)
    rw [← h] at hh
    norm_num at hh
  refine ⟨r,M,?_,?_,?_,hM,?_,?_,?_⟩
  · exact lt_min (show 0 < Nat.sqrt l from below (m := 1) hl) (by positivity)
  · refine (Nat.mul_le_mul_left 2 hr₂).trans ?_
    rw [← pow_succ', show 2*g-4+1 = 2*g-3 by omega] <;> exact le_rfl
  · have hs : r*r ≤ l := (Nat.mul_le_mul hr₁ hr₁).trans (Nat.sqrt_le _)
    rw [mul_pow (2:ℕ) r, sq r]
    omega
  · exact (pow_le_pow_iff_left₀ hm₀ (by positivity)
      (by decide : (8:ℕ) ≠ 0)).mp (hm₁.trans hmax)
  · let A := (3*(binSpan (2*g):ℝ)^2)^4
    let B := (16*(989/1000)^2*2^(2*g):ℝ)^4
    have hA : 0 ≤ A := by unfold A; positivity
    have hprice : A * M^8 ≤ B * (r:ℝ)^4 := by
      unfold r
      rcases le_total (Nat.sqrt l) (2^(2*g-4)) with h | h
      · rw [min_eq_left h]
        have h₁ := (le_div_iff₀ (by positivity : 0 < (2:ℝ)^e)).mp hm₂
        apply le_of_mul_le_mul_right _ (by positivity : 0 < (2:ℝ)^e)
        calc
          _ = A * (M^8 * 2^e) := by ring
          _ ≤ A * (R^k * ((i:ℝ)+1)^2) := mul_le_mul_of_nonneg_left h₁ hA
          _ ≤ A * (R^k * (U*(Nat.sqrt l:ℝ)^2)^2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (by positivity) hu 2) (by positivity)) hA
          _ = (A*R^k*U^2) * (Nat.sqrt l:ℝ)^4 := by ring
          _ ≤ (B*2^e) * (Nat.sqrt l:ℝ)^4 :=
            mul_le_mul_of_nonneg_right small (by positivity)
          _ = _ := by ring
      · rw [min_eq_right h, Nat.cast_pow, Nat.cast_ofNat]
        exact (mul_le_mul_of_nonneg_left hm₁ hA).trans full
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity)
      (by decide : (4:ℕ) ≠ 0)).mp
    unfold A B at hprice
    calc
      _ = (3*(binSpan (2*g):ℝ)^2)^4 * M^8 := by ring
      _ ≤ (16*(989/1000)^2*2^(2*g):ℝ)^4 * (r:ℝ)^4 := hprice
      _ = _ := by ring
  · rcases le_total (R^(k+2)) (R^k * ((i:ℝ)+1)^2 / 2^e) with h | h
    · exact .inl (hm.trans (min_eq_left h))
    · exact .inr ((eq_div_iff (by positivity)).mp (hm.trans (min_eq_right h)))

private theorem residual {k e p i q h j t : ℕ} {R M : ℝ} {z : Res h}
    (hR : 0 < R) (hM : 0 < M) (hq : (i:ℝ)+1 ≤ R * (((i-q:ℕ):ℝ)+1))
    (hm : M^8 = R^(k+2) ∨ M^8 * 2^e = R^k * ((i:ℝ)+1)^2)
    (prev : (root (((i-q:ℕ):ℝ)+1))^k * coeff h z t (i-q) (j+q) ≤ (root 2)^p)
    (here : (root (((i-q:ℕ):ℝ)+1))^(k+2) * coeff h z t (i-q) (j+q) ≤ (root 2)^(e+p)) :
    (root ((i:ℝ)+1))^(k+2) * coeff h z t (i-q) (j+q) ≤ M*(root 2)^(e+p) := by
  have hc := coeff_nonneg h z t (i-q) (j+q)
  rcases hm with hm|hm
  · have hw : (root ((i:ℝ)+1))^(k+2) ≤ M*(root (((i-q:ℕ):ℝ)+1))^(k+2) := by
      apply (pow_le_pow_iff_left₀ (pow_nonneg (root_nonneg _) _)
        (mul_nonneg hM.le (pow_nonneg (root_nonneg _) _)) (by decide : (8:ℕ) ≠ 0)).mp
      rw [mul_pow, eighth_pow (by positivity), eighth_pow (by positivity), hm, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hq _
    refine (mul_le_mul_of_nonneg_right hw hc).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left here hM.le
  · have hroot := root_nonneg 2
    have hw : (root ((i:ℝ)+1))^(k+2) ≤
        (M*(root 2)^e)*(root (((i-q:ℕ):ℝ)+1))^k := by
      apply (pow_le_pow_iff_left₀ (pow_nonneg (root_nonneg _) _)
        (mul_nonneg (mul_nonneg hM.le (pow_nonneg hroot e)) (pow_nonneg (root_nonneg _) _)) (by decide : (8:ℕ) ≠ 0)).mp
      rw [mul_pow, mul_pow M, eighth_pow (by norm_num : (0:ℝ) ≤ 2),
        eighth_pow (by positivity), eighth_pow (by positivity), hm]
      calc
        _ = ((i:ℝ)+1)^k * ((i:ℝ)+1)^2 := pow_add _ _ _
        _ ≤ (R * (((i-q:ℕ):ℝ)+1))^k * ((i:ℝ)+1)^2 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hq _) (sq_nonneg _)
        _ = _ := by rw [mul_pow]; ring
    refine (mul_le_mul_of_nonneg_right hw hc).trans ?_
    rw [mul_assoc, pow_add (root 2) e p, ← mul_assoc M]
    exact mul_le_mul_of_nonneg_left prev (by positivity)

theorem pair {k p : ℕ} (prev : Stage k p) (e a mid g : ℕ)
    (bounds : k+2 ≤ 64 ∧ 54 ≤ e ∧ 2 ≤ a ∧ 2*a ≤ 70 ∧
      2 ≤ mid ∧ 2*mid ≤ 70 ∧ 2 ≤ g ∧ 2*g ≤ 70)
    (cost : Rate k e a (101/50) 2100 ∧ Rate k e mid (9/2) (202/100) ∧
      Rate k e g (49/10) (1291/1000)) :
    Stage (k+2) (e+p) := by
  obtain ⟨hk,he,ha,ha',hm,hm',hg,hg'⟩ := bounds
  let C := (root 2)^(e+p)
  have hC : 1 ≤ C := by simpa using (moment_scale (e := 0) (p := e+p) (by omega))
  intro h z hz t i j hij
  induction t using Nat.strongRecOn generalizing i j with
  | ind t ih =>
    by_cases hi : 2^27 ≤ i
    · let n := 199*i/250
      by_cases ht : 2*n+2 ≤ t
      · let b := red z t j (fun _ => 0) 0
        by_cases hl : depth b < i/2048
        · exact shallow hz hk hi hij (by omega) (zero_le_one.trans hC) hl ih
        have hne : b ≠ 0 := red_nonzero (n := 0) (c := fun _ => 0) (k := 0)
          hz hij t (by simp) le_rfl
        have hc := red_centered z hij t (fun _ => 0) 0 0 le_rfl
        obtain ⟨hb,hs,_,_⟩ := depth_spec hne hc
        have hu := Window.depth_room hne hc
        let l := depth b
        have step (d : ℕ) (R U : ℝ) (hd : 2 ≤ d) (hd' : 2*d ≤ 70)
            (hcost : Rate k e d R U)
            (hroom : (i:ℝ)+1 ≤ U * (Nat.sqrt l : ℝ)^2)
            (hbound : ∀ q ≤ l+1+i/384+2*d, q ≤ i ∧
              (i:ℝ)+1 ≤ R * (((i-q:ℕ):ℝ)+1)) :
            (root ((i:ℝ)+1))^(k+2) * coeff h z t i j ≤ C := by
          obtain ⟨s,M,hs₀,hs₁,hf,hM,hmax,hdM,hfactor⟩ :=
            radius hd (by omega : 1 ≤ l) hroom hcost
          let r := t-2*d-2*(l+1)
          have hr : r+2*d+2*(l+1)=t := by omega
          have hres (q : ℕ) (hq : q ≤ l+1+i/384+2*d) :
              (root ((i:ℝ)+1))^(k+2) * coeff h z r (i-q) (j+q) ≤ M*C := by
            obtain ⟨hq₀,hq₁⟩ := hbound q hq
            have heq : i-q+(j+q)=h := by omega
            exact residual (k := k) (p := p) (e := e) (q := q) hcost.1 hM hq₁ hfactor
              (prev h z hz r (i-q) (j+q) heq) (ih r (by omega) (i-q) (j+q) heq)
          have hh := deep (z := z) (l := l) (k := k+2) r (reduced b) hi hij (by omega)
            (by omega) hf hs₀ hs₁ hd hd' hC hM hmax hdM (by rw [hr]; exact hb) hs
            (dominate (k := k+2) (r := 8) i hk) hres
          rwa [hr] at hh
        have hsq := sq_nonneg (Nat.sqrt l : ℝ)
        have hsmall := round_room (by omega : 256*256 ≤ l)
        norm_num at hsmall
        by_cases half : 2*l < i
        · refine step a (101/50) 2100 ha ha' cost.1 ?_ ?_
          · have hu₀ : (i:ℝ)+1 ≤ 2048*((l:ℝ)+1) := by
              exact_mod_cast (show i+1 ≤ 2048*(l+1) by omega)
            linarith only [hu₀, hsmall, hsq]
          intro q hq
          refine ⟨by omega,?_⟩
          have he : 50*((i:ℝ)+1) ≤ 101*(((i-q:ℕ):ℝ)+1) := by
            exact_mod_cast (show 50*(i+1) ≤ 101*(i-q+1) by omega)
          linarith only [he]
        by_cases third : 40*l < 31*i
        · refine step mid (9/2) (202/100) hm hm' cost.2.1 ?_ ?_
          · have hu₀ : (i:ℝ)+1 ≤ 2*((l:ℝ)+1) := by
              exact_mod_cast (show i+1 ≤ 2*(l+1) by omega)
            linarith only [hu₀, hsmall, hsq]
          intro q hq
          refine ⟨by omega,?_⟩
          have he : 2*((i:ℝ)+1) ≤ 9*(((i-q:ℕ):ℝ)+1) := by
            exact_mod_cast (show 2*(i+1) ≤ 9*(i-q+1) by omega)
          linarith only [he]
        · refine step g (49/10) (1291/1000) hg hg' cost.2.2 ?_ ?_
          · have hu₀ : 31*((i:ℝ)+1) ≤ 40*((l:ℝ)+1) := by
              exact_mod_cast (show 31*(i+1) ≤ 40*(l+1) by omega)
            have hlarge := round_room (by omega : 10000*10000 ≤ l)
            norm_num at hlarge
            linarith only [hu₀, hlarge, hsq]
          intro q hq
          refine ⟨by omega,?_⟩
          have he : 10*((i:ℝ)+1) ≤ 49*(((i-q:ℕ):ℝ)+1) := by
            exact_mod_cast (show 10*(i+1) ≤ 49*(i-q+1) by omega)
          linarith only [he]
      · exact (short (z := z) (j := j) hi (by omega : t ≤ 2*(199*i/250)+1)
          (dominate (k := k+2) (r := 8) i hk)).trans hC
    · have ht : (i:ℝ)+1 ≤ 2^27 := by exact_mod_cast (show i+1 ≤ 2^27 by omega)
      have hs : (root ((i:ℝ)+1))^2 ≤ (root 2)^e := by
        apply (pow_le_pow_iff_left₀ (pow_nonneg (root_nonneg _) _)
          (pow_nonneg (root_nonneg _) _) (by decide : (8:ℕ) ≠ 0)).mp
        rw [eighth_pow (by positivity), eighth_pow (by norm_num)]
        refine (pow_le_pow_left₀ (by positivity) ht 2).trans ?_
        rw [← pow_mul]
        exact pow_le_pow_right₀ (by norm_num) he
      rw [pow_add (root ((i:ℝ)+1)) k 2, mul_comm ((root ((i:ℝ)+1))^k), mul_assoc, pow_add (root 2) e p]
      exact mul_le_mul hs (prev h z hz t i j hij)
        (mul_nonneg (pow_nonneg (root_nonneg _) _) (coeff_nonneg h z t i j))
        (pow_nonneg (root_nonneg _) _)

private theorem width6 : binSpan (2*6) = 195 := by decide +kernel
private theorem width7 : binSpan (2*7) = 395 := by decide +kernel
private theorem width8 : binSpan (2*8) = 812 := by decide +kernel
private theorem width9 : binSpan (2*9) = 1669 := by decide +kernel
private theorem width10 : binSpan (2*10) = 3412 := by decide +kernel
private theorem width11 : binSpan (2*11) = 6992 := by decide +kernel
private theorem width12 : binSpan (2*12) = 14283 := by decide +kernel
private theorem width13 : binSpan (2*13) = 29147 := by decide +kernel
private theorem width14 : binSpan (2*14) = 59398 := by decide +kernel
private theorem width15 : binSpan (2*15) = 120889 := by decide +kernel
private theorem width16 : binSpan (2*16) = 245763 := by decide +kernel
private theorem width17 : binSpan (2*17) = 499156 := by decide +kernel
private theorem width18 : binSpan (2*18) = 1012900 := by decide +kernel
private theorem width19 : binSpan (2*19) = 2053770 := by decide +kernel
private theorem width20 : binSpan (2*20) = 4161301 := by decide +kernel
private theorem width21 : binSpan (2*21) = 8426117 := by decide +kernel
private theorem width22 : binSpan (2*22) = 17051900 := by decide +kernel

private theorem row22 : Eighth.Stage 22 398 :=
  Paired.pair Warmup.row20 54 6 9 9 (by decide)
    (by unfold Rate; rw [width6, width9]; norm_num)

private theorem row24 : Eighth.Stage 24 454 :=
  Paired.pair row22 56 6 10 10 (by decide)
    (by unfold Rate; rw [width6, width10]; norm_num)

private theorem row26 : Eighth.Stage 26 515 :=
  Paired.pair row24 61 6 10 10 (by decide)
    (by unfold Rate; rw [width6, width10]; norm_num)

private theorem row28 : Eighth.Stage 28 580 :=
  Paired.pair row26 65 6 11 11 (by decide)
    (by unfold Rate; rw [width6, width11]; norm_num)

private theorem row30 : Eighth.Stage 30 650 :=
  Paired.pair row28 70 7 11 12 (by decide)
    (by unfold Rate; rw [width7, width11, width12]; norm_num)

private theorem row32 : Eighth.Stage 32 725 :=
  Paired.pair row30 75 7 12 12 (by decide)
    (by unfold Rate; rw [width7, width12]; norm_num)

private theorem row34 : Eighth.Stage 34 805 :=
  Paired.pair row32 80 7 12 13 (by decide)
    (by unfold Rate; rw [width7, width12, width13]; norm_num)

private theorem row36 : Eighth.Stage 36 889 :=
  Paired.pair row34 84 7 13 13 (by decide)
    (by unfold Rate; rw [width7, width13]; norm_num)

private theorem row38 : Eighth.Stage 38 978 :=
  Paired.pair row36 89 8 13 14 (by decide)
    (by unfold Rate; rw [width8, width13, width14]; norm_num)

private theorem row40 : Eighth.Stage 40 1072 :=
  Paired.pair row38 94 8 14 15 (by decide)
    (by unfold Rate; rw [width8, width14, width15]; norm_num)

private theorem row42 : Eighth.Stage 42 1170 :=
  Paired.pair row40 98 8 15 15 (by decide)
    (by unfold Rate; rw [width8, width15]; norm_num)

private theorem row44 : Eighth.Stage 44 1273 :=
  Paired.pair row42 103 9 15 16 (by decide)
    (by unfold Rate; rw [width9, width15, width16]; norm_num)

private theorem row46 : Eighth.Stage 46 1381 :=
  Paired.pair row44 108 9 16 16 (by decide)
    (by unfold Rate; rw [width9, width16]; norm_num)

private theorem row48 : Eighth.Stage 48 1494 :=
  Paired.pair row46 113 9 16 17 (by decide)
    (by unfold Rate; rw [width9, width16, width17]; norm_num)

private theorem row50 : Eighth.Stage 50 1611 :=
  Paired.pair row48 117 9 17 18 (by decide)
    (by unfold Rate; rw [width9, width17, width18]; norm_num)

private theorem row52 : Eighth.Stage 52 1733 :=
  Paired.pair row50 122 10 17 18 (by decide)
    (by unfold Rate; rw [width10, width17, width18]; norm_num)

private theorem row54 : Eighth.Stage 54 1860 :=
  Paired.pair row52 127 10 18 19 (by decide)
    (by unfold Rate; rw [width10, width18, width19]; norm_num)

private theorem row56 : Eighth.Stage 56 1991 :=
  Paired.pair row54 131 10 18 19 (by decide)
    (by unfold Rate; rw [width10, width18, width19]; norm_num)

private theorem row58 : Eighth.Stage 58 2127 :=
  Paired.pair row56 136 10 19 20 (by decide)
    (by unfold Rate; rw [width10, width19, width20]; norm_num)

private theorem row60 : Eighth.Stage 60 2268 :=
  Paired.pair row58 141 11 20 20 (by decide)
    (by unfold Rate; rw [width11, width20]; norm_num)

private theorem row62 : Eighth.Stage 62 2413 :=
  Paired.pair row60 145 11 20 21 (by decide)
    (by unfold Rate; rw [width11, width20, width21]; norm_num)

private theorem row64 : Eighth.Stage 64 2563 :=
  Paired.pair row62 150 11 21 22 (by decide)
    (by unfold Rate; rw [width11, width21, width22]; norm_num)

private theorem finish7 {p q : ℕ} (last : Eighth.Stage 56 p) (h : p ≤ 8*q) : Staged.Bound 7 q := by
  intro u z hz t i b hi
  have aux := last u z hz t i b hi
  rw [show (56:ℕ) = 8*7 by decide, pow_mul, Eighth.root_eight (by positivity)] at aux
  refine aux.trans ?_
  apply (pow_le_pow_iff_left₀ (pow_nonneg (Eighth.root_nonneg _) _) (by positivity)
    (by decide : (8:ℕ) ≠ 0)).mp
  rw [Eighth.eighth_pow (by norm_num), ← pow_mul, Nat.mul_comm q 8]
  exact pow_le_pow_right₀ (by norm_num) h

theorem bound7 : Staged.Bound 7 249 := finish7 row56 (by decide)
theorem bound8 : Staged.Bound 8 321 := Eighth.finish row64 (by decide)

end Paired

theorem paired7 : Staged.Bound 7 249 := Paired.bound7
theorem paired8 : Staged.Bound 8 321 := Paired.bound8

#print axioms paired7
#print axioms paired8
end CollatzDeltaOne.Positive.Windows.Refined
end
