import AttackOnCollatz.Providers.PetojevicTamura.OriginalBridge

set_option autoImplicit false
noncomputable section

namespace AttackOnCollatz.ProviderRate
open UniformCoalescence

/-- This bridge uses the imported signed-chain theorem, not an additional axiom. -/
theorem survival_le_one_local (t : ℕ) (s : PairState) : survival t s ≤ 1 := by
  induction t generalizing s with
  | zero => unfold survival mean; split <;> norm_num
  | succ t ih =>
    change (survival t (step s false)+survival t (step s true))/2≤1
    linarith [ih (step s false),ih (step s true)]

def burnConstant : ℝ := 25+24/Real.log 2

theorem burnConstant_pos : 0<burnConstant := by
  unfold burnConstant
  have h : 0<Real.log 2 := Real.log_pos (by norm_num)
  positivity

theorem burnLength_log_le (d : ℕ) (hd : 0<d) :
    (burnLength d : ℝ)+1≤burnConstant*(1+Real.log (2+(d : ℝ))) := by
  let k := Nat.clog 2 (d+1)
  have hk : 1≤k := Nat.clog_pos (by decide) (by omega)
  have hpred : k-1=k.pred := by omega
  have hp : (2 : ℕ)^(k-1)<d+1 := by
    rw [hpred]
    exact Nat.pow_pred_clog_lt_self (by decide : 1<2) (by omega : 1<d+1)
  have hpR : (2 : ℝ)^(k-1)<(d : ℝ)+1 := by exact_mod_cast hp
  have hl := Real.log_lt_log (by positivity : 0<(2 : ℝ)^(k-1)) hpR
  rw [Real.log_pow,Nat.cast_sub hk,Nat.cast_one] at hl
  have hL2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hlog : Real.log ((d : ℝ)+1)≤Real.log (2+(d : ℝ)) :=
    Real.log_le_log (by positivity) (by linarith)
  have hlog0 : 0≤Real.log (2+(d : ℝ)) := Real.log_nonneg (by positivity)
  have hkbound : (k : ℝ)≤1+Real.log (2+(d : ℝ))/Real.log 2 := by
    have hh : (k : ℝ)-1≤Real.log (2+(d : ℝ))/Real.log 2 :=
      (le_div_iff₀ hL2).mpr (hl.le.trans hlog)
    linarith
  change ((24*k : ℕ) : ℝ)+1≤_
  push_cast
  calc
    _≤24*(1+Real.log (2+(d : ℝ))/Real.log 2)+1 := by linarith
    _=25+(24/Real.log 2)*Real.log (2+(d : ℝ)) := by ring
    _≤burnConstant*(1+Real.log (2+(d : ℝ))) := by
      unfold burnConstant
      have hnon : 0≤24/Real.log 2 := by positivity
      have hnon' : 0≤25*Real.log (2+(d : ℝ)) := by positivity
      linarith only [hnon,hnon']

/-- The precise all-depth logarithmic shift rate follows from the upstream
state-tail and burn-in endpoints. Small depths use survival <= 1. -/
theorem quantitative_signed_survival :
    ∃ C : ℝ, 0<C ∧ ∀ t d : ℕ, 0<t → 0<d →
      survival t ⟨0,(d : ℤ)⟩ ≤
      C*Real.sqrt ((1+Real.log (2+(d : ℝ)))/((t : ℝ)+1)) := by
  obtain ⟨C,hC,htail⟩ := PetojevicTamura.OriginalBridge.state_tail
  refine ⟨70*(C+1)*Real.sqrt burnConstant,
    by have h := burnConstant_pos; positivity,?_⟩
  intro t d ht hd
  let b := burnLength d
  let T : ℝ := (t : ℝ)+1
  let B : ℝ := (b : ℝ)+1
  let L : ℝ := 1+Real.log (2+(d : ℝ))
  let Z := Real.sqrt (B/T)
  let R := Real.sqrt (L/T)
  have hT : 0<T := by dsimp [T]; positivity
  have hB : 0<B := by dsimp [B]; positivity
  have hA := burnConstant_pos
  have hL : 0<L := by
    dsimp [L]
    have h := Real.log_nonneg (show (1 : ℝ)≤2+(d : ℝ) by positivity)
    linarith
  have hBZ : B≤burnConstant*L := burnLength_log_le d hd
  have hZ0 : 0≤Z := Real.sqrt_nonneg _
  have hZR : Z≤Real.sqrt burnConstant*R := by
    calc
      Z≤Real.sqrt ((burnConstant*L)/T) :=
        Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hBZ hT.le)
      _=Real.sqrt (burnConstant*(L/T)) := by ring_nf
      _=_ := by rw [Real.sqrt_mul hA.le]; rfl
  have hsurv : survival t ⟨0,(d : ℤ)⟩≤70*(C+1)*Z := by
    by_cases hshort : t<2*(b+1)
    · have hsmall : T≤2*B := by
        dsimp [T,B]
        exact_mod_cast (show t+1≤2*(b+1) by omega)
      have hhalf : (1/2 : ℝ)≤Z := by
        apply Real.le_sqrt_of_sq_le
        apply (le_div_iff₀ hT).mpr
        linarith
      calc
        _≤1 := survival_le_one_local _ _
        _≤2*Z := by linarith
        _≤_ := by
          apply mul_le_mul_of_nonneg_right _ hZ0
          linarith
    · let u := t-b
      have hu : 1≤u := by dsimp [u]; omega
      have hbu : b+u=t := by dsimp [u]; omega
      have huR : 0<(u : ℝ) := by exact_mod_cast hu
      have htu : T≤2*(u : ℝ) := by
        dsimp [T]
        exact_mod_cast (show t+1≤2*u by dsimp [u]; omega)
      have hraw := survival_after_burn C hC.le htail d (d : ℤ)
        (by simp) u hu
      change survival (b+u) ⟨0,(d : ℤ)⟩ ≤
        C*(Real.sqrt (b : ℝ)+34)/Real.sqrt (u : ℝ) at hraw
      rw [hbu] at hraw
      have hrootB : 1≤Real.sqrt B := Real.one_le_sqrt.mpr (by dsimp [B]; positivity)
      have hrootb : Real.sqrt (b : ℝ)≤Real.sqrt B :=
        Real.sqrt_le_sqrt (by dsimp [B]; linarith)
      have hnum : Real.sqrt (b : ℝ)+34≤35*Real.sqrt B := by linarith
      have hfrac : B/(u : ℝ)≤4*B/T := by
        apply (div_le_div_iff₀ huR hT).mpr
        calc
          _≤B*(4*(u : ℝ)) := mul_le_mul_of_nonneg_left (by linarith) hB.le
          _=_ := by ring
      have hroot : Real.sqrt B/Real.sqrt (u : ℝ)≤2*Z := by
        rw [← Real.sqrt_div hB.le]
        calc
          _≤Real.sqrt (4*B/T) := Real.sqrt_le_sqrt hfrac
          _=Real.sqrt (4*(B/T)) := by ring_nf
          _=_ := by rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤4)]; norm_num [Z]
      calc
        _≤C*(Real.sqrt (b : ℝ)+34)/Real.sqrt (u : ℝ) := hraw
        _≤C*(35*Real.sqrt B)/Real.sqrt (u : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnum hC.le) (Real.sqrt_nonneg _)
        _=(35*C)*(Real.sqrt B/Real.sqrt (u : ℝ)) := by ring
        _≤(35*C)*(2*Z) := mul_le_mul_of_nonneg_left hroot (by positivity)
        _≤_ := by nlinarith only [hZ0,hC]
  calc
    _≤70*(C+1)*Z := hsurv
    _≤70*(C+1)*(Real.sqrt burnConstant*R) :=
      mul_le_mul_of_nonneg_left hZR (by positivity)
    _=_ := by dsimp [R,L,T]; ring

end AttackOnCollatz.ProviderRate
