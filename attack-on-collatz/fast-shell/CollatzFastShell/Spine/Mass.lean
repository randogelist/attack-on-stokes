import CollatzFastShell.Spine.Defs

/-! BX43. Finite ternary rows and a capped depth-28 refinement.
The verification predicate uses only natural arithmetic. The four fields of
`MassData` are consequences of the predicate, never additional assumptions. -/
namespace CollatzFastShell

set_option autoImplicit false

structure LocalMass where
  w : ℕ → ℕ → ℕ → ℕ → ℝ
  stop : ∀ N j d x b : ℕ, 0 < x → d ≤ 32 → N ≤ 2*(2^b*x) →
    (b = 0 ∨ d+2*b ≤ 14) → w N j d x ≤ 1
  step : ∀ N j d x : ℕ, x%3 = 2 → d ≤ 32 →
    w N j d x ≤ w N (j-1) (min 32 (d+4)) (4*x) +
      (if x%9 = 2 ∧ 1 ≤ d then w N (j-1) (d-1) ((4*x-2)/3) else 0) +
      (if x%9 = 8 ∧ 3 ≤ d then w N (j-1) (d-3) ((2*x-1)/3) else 0)

structure MassData extends LocalMass where
  root : ∀ N : ℕ, 16 < N → scale N / 128 < w N 28 16 8

/-- An independent baseline. One output follows from every valid cut,
    even without a table large enough to give a power bound. -/
noncomputable def unitMass : LocalMass where
  w _ _ _ _ := 1
  stop _ _ _ _ _ _ _ _ _ := le_rfl
  step _ _ _ _ _ _ := by split_ifs <;> norm_num

structure RowTable where
  h : Fin 33 → Fin 531441 → ℕ
  cap : Fin 33 → ℕ

namespace RowTable

def D : ℕ := 1000000
def H : ℕ := 143971536

def row (t : RowTable) (d x : ℕ) : ℕ :=
  t.h ⟨d % 33, Nat.mod_lt _ (by decide)⟩
      ⟨x / 3 % 531441, Nat.mod_lt _ (by decide)⟩

def limit (t : RowTable) (d : ℕ) : ℕ :=
  t.cap ⟨d % 33, Nat.mod_lt _ (by decide)⟩

/-- Only use the rounded correction if its exact local bound holds.
This makes refinement sound for every table, including an untrusted one. -/
def fee (refined : Bool) (k x y u : ℕ) : ℕ :=
  if refined then
    let a := k * u * (40*x + 17) / (40*x)
    if a^20 * y^17 ≤ (D*u)^20 * x^17 then a else 0
  else k*u

def support (refined : Bool) (f : ℕ → ℕ → ℕ) (d x : ℕ) : ℕ :=
  307786 * f (min 32 (d+4)) (4*x) +
  (if x%9 = 2 ∧ 1 ≤ d then
    fee refined 783072 x ((4*x-2)/3) (f (d-1) ((4*x-2)/3)) else 0) +
  (if x%9 = 8 ∧ 3 ≤ d then
    fee refined 1411489 x ((2*x-1)/3) (f (d-3) ((2*x-1)/3)) else 0)

/-- F₀ is periodic. Later refinements evaluate the actual positive integer. -/
def value (t : RowTable) : ℕ → ℕ → ℕ → ℕ
  | 0 => t.row
  | j+1 => fun d x => min (t.limit d) (support true (value t j) d x / D)

/-- The modulus 3^14 covers every lift needed by a division by three.
Repeated rows cause no change in this finite predicate. -/
def Valid (t : RowTable) : Prop :=
  (∀ d : Fin 33, ∀ r : Fin 531441, t.h d r ≤ t.cap d) ∧
  (∀ d : Fin 33, (t.cap d)^20 * (2^((14-d.val)/2))^17 ≤ H^20) ∧
  (∀ d : Fin 33, ∀ z : Fin 4782969, z.val % 3 = 2 →
    D * t.row d.val z.val ≤ support false t.row d.val z.val) ∧
  H^20 * 16^17 < (128 * t.value 28 16 8)^20

instance (t : RowTable) : Decidable t.Valid := by
  unfold Valid
  infer_instance

end RowTable

/-- Only the integer table, its caps and the bounded checks are needed. -/
structure FiniteCertificate where
  table : RowTable
  checked : table.Valid

namespace RowTable

private theorem index_shift (a b k : ℕ) (h : a = b + k * 531441) :
    b % 531441 = a % 531441 := by
  rw [h, Nat.add_mul_mod_self_right]

private theorem row_eq (t : RowTable) (d a b : ℕ)
    (h : a / 3 % 531441 = b / 3 % 531441) : t.row d a = t.row d b := by
  unfold row
  apply congrArg (t.h ⟨d % 33, Nat.mod_lt _ (by decide)⟩)
  exact Fin.ext h

/-- Reducing the parent modulo 3^14 preserves all child lookups. -/
private theorem periodic (t : RowTable) (v : t.Valid) (d x : ℕ)
    (hx : x%3 = 2) (hd : d ≤ 32) :
    D * t.row d x ≤ support false t.row d x := by
  let z := x % 4782969
  let k := x / 4782969
  have eq : z + 4782969*k = x := Nat.mod_add_div x 4782969
  have hz : z % 3 = 2 := (Nat.mod_mod_of_dvd x (by decide : 3 ∣ 4782969)).trans hx
  have hz9 : z % 9 = x % 9 := Nat.mod_mod_of_dvd x (by decide : 9 ∣ 4782969)
  have hz2 : 2 ≤ z := by rw [← hz]; exact Nat.mod_le z 3
  -- The uncompressed lookup divides by three once. An odd arm divides twice.
  have liftOne (a b m : ℕ) (e : a = b + m * 1594323) :
      b / 3 % 531441 = a / 3 % 531441 := by
    apply index_shift _ _ m
    rw [e, show m * 1594323 = m * 531441 * 3 by ring,
      Nat.add_mul_div_right _ _ (by decide : 0 < 3)]
  have liftTwo (a b m : ℕ) (e : a = b + m * 4782969) :
      b / 3 / 3 % 531441 = a / 3 / 3 % 531441 := by
    apply index_shift _ _ m
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, e,
      show m * 4782969 = m * 531441 * (3*3) by ring,
      Nat.add_mul_div_right _ _ (by decide : 0 < 3*3)]
  have r₀ : t.row d z = t.row d x := by
    apply row_eq
    apply liftOne _ _ (3*k)
    rw [← eq]
    ring
  have r₁ : t.row (min 32 (d+4)) (4*z) = t.row (min 32 (d+4)) (4*x) := by
    apply row_eq
    apply liftOne _ _ (12*k)
    rw [← eq]
    ring
  have r₂ : t.row (d-1) ((4*z-2)/3) = t.row (d-1) ((4*x-2)/3) := by
    apply row_eq
    apply liftTwo _ _ (4*k)
    omega
  have r₃ : t.row (d-3) ((2*z-1)/3) = t.row (d-3) ((2*x-1)/3) := by
    apply row_eq
    apply liftTwo _ _ (2*k)
    omega
  have h : D * t.row d z ≤ support false t.row d z :=
    v.2.2.1 ⟨d, by omega⟩ ⟨z, Nat.mod_lt _ (by decide)⟩ hz
  have hf (w u y a : ℕ) : fee false w u y a = w*a := rfl
  simpa only [support, hf, hz9, r₀, r₁, r₂, r₃] using h

private theorem budget (t : RowTable) (v : t.Valid) (j d x : ℕ)
    (hx : x%3 = 2) (hd : d ≤ 32) :
    D * t.value j d x ≤ support (decide (0 < j)) (t.value (j-1)) d x := by
  cases j with
  | zero => exact periodic t v d x hx hd
  | succ j =>
    rw [show decide (0 < Nat.succ j) = true by simp, Nat.succ_sub_one]
    change D * min (t.limit d) (support true (t.value j) d x / D) ≤ support true (t.value j) d x
    exact (Nat.mul_le_mul_left D (min_le_right _ _)).trans
      (Nat.mul_div_le (support true (t.value j) d x) D)

private theorem capped (t : RowTable) (v : t.Valid) (j d x : ℕ) (hd : d ≤ 32) :
    (t.value j d x)^20 * (2^((14-d)/2))^17 ≤ H^20 := by
  have h : t.value j d x ≤ t.limit d := by
    cases j with
    | zero =>
      exact v.1 ⟨d % 33, Nat.mod_lt _ (by decide)⟩
        ⟨x / 3 % 531441, Nat.mod_lt _ (by decide)⟩
    | succ j => exact min_le_left _ _
  refine (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h 20)).trans ?_
  have h' := v.2.1 ⟨d % 33, Nat.mod_lt _ (by decide)⟩
  have e : d % 33 = d := Nat.mod_eq_of_lt (by omega)
  change t.limit d ^ 20 * (2^((14-d%33)/2))^17 ≤ H^20 at h'
  rw [e] at h'
  exact h'

/-- Homogeneous estimates for the three arms without the refinement. -/
private theorem homogeneous {k p q x y : ℕ} (u : ℕ) (hq : 0 < q)
    (hc : k^20 * p^17 ≤ D^20 * q^17) (hy : q*y ≤ p*x) :
    (k*u)^20 * y^17 ≤ (D*u)^20 * x^17 := by
  refine Nat.le_of_mul_le_mul_left ?_ (pow_pos hq 17)
  calc
    q^17 * ((k*u)^20 * y^17) = k^20 * u^20 * (q*y)^17 := by ring
    _ ≤ k^20 * u^20 * (p*x)^17 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hy 17)
    _ = k^20 * p^17 * (u^20*x^17) := by ring
    _ ≤ D^20 * q^17 * (u^20*x^17) := Nat.mul_le_mul_right _ hc
    _ = q^17 * ((D*u)^20 * x^17) := by ring

private theorem fee_safe (r : Bool) {k x y u : ℕ}
    (h : (k*u)^20 * y^17 ≤ (D*u)^20 * x^17) :
    (fee r k x y u)^20 * y^17 ≤ (D*u)^20 * x^17 := by
  cases r with
  | false => exact h
  | true =>
    let a := k * u * (40*x + 17) / (40*x)
    change (if a^20 * y^17 ≤ (D*u)^20 * x^17 then a else 0)^20 * y^17 ≤ _
    by_cases ha : a^20 * y^17 ≤ (D*u)^20 * x^17
    · rw [if_pos ha]
      exact ha
    · simp [ha]

private theorem scale_pow (x : ℕ) :
    (scale x)^20 = (x : ℝ)^17 := by
  unfold scale
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg x),
    show (17/20 : ℝ) * ((20 : ℕ) : ℝ) = ((17 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast]

private theorem scale_nn (x : ℕ) : 0 ≤ scale x :=
  Real.rpow_nonneg (Nat.cast_nonneg x) _

private theorem scale_pos {x : ℕ} (h : 0 < x) : 0 < scale x :=
  Real.rpow_pos_of_pos (by exact_mod_cast h) _

private theorem convert_le {a b x y : ℕ} (h : a^20 * x^17 ≤ b^20 * y^17) :
    (a : ℝ) * scale x ≤ (b : ℝ) * scale y := by
  apply (Real.rpow_le_rpow_iff (mul_nonneg (Nat.cast_nonneg a) (scale_nn x))
    (mul_nonneg (Nat.cast_nonneg b) (scale_nn y))
    (show (0 : ℝ) < ((20 : ℕ) : ℝ) by norm_num)).mp
  rw [Real.rpow_natCast, Real.rpow_natCast, mul_pow, mul_pow,
    scale_pow x, scale_pow y]
  exact_mod_cast h

private theorem convert_lt {a b x : ℕ} (h : a^20 * x^17 < b^20) :
    (a : ℝ) * scale x < (b : ℝ) := by
  apply (Real.rpow_lt_rpow_iff (mul_nonneg (Nat.cast_nonneg a) (scale_nn x))
    (Nat.cast_nonneg b) (show (0 : ℝ) < ((20 : ℕ) : ℝ) by norm_num)).mp
  rw [Real.rpow_natCast, Real.rpow_natCast, mul_pow, scale_pow x]
  exact_mod_cast h

/-- Weight normalized so every terminal charge is at most one. -/
noncomputable def mass (N x a : ℕ) : ℝ :=
  ((a : ℝ) / scale x) * (scale N / ((H : ℝ) * scale 2))

private theorem mass_eq (N x a : ℕ) :
    mass N x a = ((a : ℝ) * scale N) / ((H : ℝ) * scale (↑(2*x : ℕ))) := by
  have he : scale (↑(2*x : ℕ)) = scale 2 * scale x := by
    unfold scale
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by norm_num) (by positivity)]
  rw [mass, he, div_mul_div_comm]
  rw [show scale x * ((H : ℝ) * scale 2) = (H : ℝ) * (scale 2 * scale x) by ring]

private theorem mass_add (N x a b : ℕ) :
    mass N x (a+b) = mass N x a + mass N x b := by
  simp only [mass, Nat.cast_add, add_div, add_mul]

private theorem mass_D (N x a : ℕ) :
    mass N x (D*a) = (D : ℝ) * mass N x a := by
  unfold mass
  rw [Nat.cast_mul]
  ring

private theorem mass_zero (N x : ℕ) : mass N x 0 = 0 := by simp [mass]

private theorem mass_mono (N x : ℕ) {a b : ℕ} (h : a ≤ b) :
    mass N x a ≤ mass N x b := by
  have h₂ : 0 ≤ scale 2 := Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _
  unfold mass
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (by exact_mod_cast h) (scale_nn x))
    (div_nonneg (scale_nn N) (mul_nonneg (Nat.cast_nonneg H) h₂))

private theorem transfer (N : ℕ) {x y a b : ℕ} (hx : 0 < x) (hy : 0 < y)
    (h : a^20 * y^17 ≤ (D*b)^20 * x^17) :
    mass N x a ≤ (D : ℝ) * mass N y b := by
  have h₂ : 0 ≤ scale 2 := Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _
  rw [← mass_D]
  unfold mass
  exact mul_le_mul_of_nonneg_right
    ((div_le_div_iff₀ (scale_pos hx) (scale_pos hy)).mpr (convert_le h))
    (div_nonneg (scale_nn N) (mul_nonneg (Nat.cast_nonneg H) h₂))

private theorem expand_mass (N x d : ℕ) (r : Bool) (f : ℕ → ℕ → ℕ) (hx : x%3 = 2) :
    mass N x (support r f d x) ≤ (D : ℝ) *
      (mass N (4*x) (f (min 32 (d+4)) (4*x)) +
       (if x%9 = 2 ∧ 1 ≤ d then mass N ((4*x-2)/3) (f (d-1) ((4*x-2)/3)) else 0) +
       (if x%9 = 8 ∧ 3 ≤ d then mass N ((2*x-1)/3) (f (d-3) ((2*x-1)/3)) else 0)) := by
  have hp : 0 < x := by omega
  simp only [support, mass_add, mul_add]
  refine add_le_add (add_le_add ?_ ?_) ?_
  · refine transfer N hp (show 0 < 4*x by omega) ?_
    exact homogeneous (k := 307786) (p := 4) (q := 1) (x := x) (y := 4*x)
      (f (min 32 (d+4)) (4*x)) (by decide) (by decide) (by omega)
  · by_cases h : x%9 = 2 ∧ 1 ≤ d
    · simp only [if_pos h]
      refine transfer N hp (show 0 < (4*x-2)/3 by omega) ?_
      exact fee_safe r (homogeneous (k := 783072) (p := 4) (q := 3) (x := x)
        (y := (4*x-2)/3) (f (d-1) ((4*x-2)/3)) (by decide) (by decide) (by omega))
    · simp only [if_neg h, mass_zero, mul_zero, le_refl]
  · by_cases h : x%9 = 8 ∧ 3 ≤ d
    · simp only [if_pos h]
      refine transfer N hp (show 0 < (2*x-1)/3 by omega) ?_
      exact fee_safe r (homogeneous (k := 1411489) (p := 2) (q := 3) (x := x)
        (y := (2*x-1)/3) (f (d-3) ((2*x-1)/3)) (by decide) (by decide) (by omega))
    · simp only [if_neg h, mass_zero, mul_zero, le_refl]

private theorem initial (t : RowTable) (v : t.Valid) (N : ℕ) (hN : 16 < N) :
    scale N / 128 < mass N 8 (t.value 28 16 8) := by
  have h : (H : ℝ) * scale (↑(16 : ℕ)) < 128 * (t.value 28 16 8 : ℝ) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using convert_lt v.2.2.2
  have hh : 0 < (H : ℝ) := by norm_num [H]
  have hw : 0 < scale (↑(2*8 : ℕ)) := scale_pos (by decide)
  rw [mass_eq, div_lt_div_iff₀ (by norm_num) (mul_pos hh hw)]
  have he : scale (↑(2*8 : ℕ)) = scale (↑(16 : ℕ)) := by rfl
  rw [he]
  exact (mul_lt_mul_of_pos_left h (scale_pos (show 0 < N by omega))).trans_eq (by ring)

private theorem terminal (t : RowTable) (v : t.Valid) (N j d x b : ℕ)
    (hx : 0 < x) (hd : d ≤ 32) (hN : N ≤ 2*(2^b*x)) (hb : b = 0 ∨ d+2*b ≤ 14) :
    mass N x (t.value j d x) ≤ 1 := by
  have hb' : b ≤ (14-d)/2 := by omega
  have hp : (2:ℕ)^b ≤ 2^((14-d)/2) := Nat.pow_le_pow_right (by decide) hb'
  have hN' : N ≤ 2^((14-d)/2) * (2*x) := calc
    N ≤ 2*(2^b*x) := hN
    _ ≤ 2*(2^((14-d)/2)*x) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right x hp)
    _ = _ := by ring
  have h : (t.value j d x)^20 * N^17 ≤ H^20 * (2*x)^17 := calc
    _ ≤ (t.value j d x)^20 * (2^((14-d)/2)*(2*x))^17 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hN' 17)
    _ = (t.value j d x)^20 * (2^((14-d)/2))^17 * (2*x)^17 := by
      rw [mul_pow, ← mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_right _ (capped t v j d x hd)
  have hh : 0 < (H : ℝ) := by norm_num [H]
  have hw : 0 < scale (↑(2*x : ℕ)) := scale_pos (by omega)
  rw [mass_eq, div_le_iff₀ (mul_pos hh hw), one_mul]
  exact convert_le h

end RowTable

open RowTable in
noncomputable def FiniteCertificate.toMassData (c : FiniteCertificate) : MassData where
  w N j d x := mass N x (c.table.value j d x)
  root := initial c.table c.checked
  stop := terminal c.table c.checked
  step N j d x hx hd := by
    have h := mass_mono N x (budget c.table c.checked j d x hx hd)
    rw [mass_D] at h
    have hk : 0 < (D : ℝ) := by norm_num [D]
    have h' := h.trans (expand_mass N x d (decide (0 < j)) (c.table.value (j-1)) hx)
    exact le_of_not_gt (fun hn => (not_lt_of_ge h') (mul_lt_mul_of_pos_left hn hk))

end CollatzFastShell
