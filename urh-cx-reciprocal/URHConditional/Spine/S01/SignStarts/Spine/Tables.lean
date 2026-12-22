import URHConditional.Spine.S01.SignStarts.Spine.Budget

/-! The seven plans are concrete witnesses. Each numerical comparison
is a separate proposition, so one row can be used without the others.
The integer calculation in Evidence/Check.cjs supplies no Lean facts. -/
set_option autoImplicit false
noncomputable section
namespace URHConditional.S01Core.SignStarts

def mangoldt (r : ℕ) : ℝ := ArithmeticFunction.vonMangoldt r
def rootGrowth (r : ℕ) : ℝ := Real.sqrt r * mangoldt r
def linear (r : ℕ) : ℝ := r

def zeta57Plan : Plan where
  order := fun r => min 10
    (if r < 154 then 0 else if r < 157 then 1 else if r < 164 then 2 else
     if r < 175 then 3 else if r < 192 then 4 else if r < 219 then 5 else
     if r < 263 then 6 else if r < 344 then 7 else if r < 527 then 8 else
     if r < 1231 then 9 else if r < 65537 then 10 else 5)
  poleK := 6
  split := 13232254326617009521 / 1000000000000000000
  order_le := fun _ => min_le_left _ _
  poleLo := by decide
  poleHi := by decide
  split_ge := by norm_num

def primitive195Plan : Plan where
  order := fun r => min 10
    (if r < 1601 then 0 else if r < 1633 then 1 else if r < 1702 then 2 else
     if r < 1817 then 3 else if r < 1997 then 4 else if r < 2279 then 5 else
     if r < 2742 then 6 else if r < 3588 then 7 else if r < 5502 then 8 else
     if r < 12878 then 9 else if r < 65537 then 10 else 5)
  poleK := 6
  split := 42699341907282174369 / 1000000000000000000
  order_le := fun _ => min_le_left _ _
  poleLo := by decide
  poleHi := by decide
  split_ge := by norm_num

def field51Plan : Plan where
  order := fun r => min 10
    (if r < 126 then 0 else if r < 128 then 1 else if r < 134 then 2 else
     if r < 143 then 3 else if r < 157 then 4 else if r < 179 then 5 else
     if r < 215 then 6 else if r < 281 then 7 else if r < 430 then 8 else
     if r < 1003 then 9 else if r < 65537 then 10 else 5)
  poleK := 6
  split := 11950688458183340280 / 1000000000000000000
  order_le := fun _ => min_le_left _ _
  poleLo := by decide
  poleHi := by decide
  split_ge := by norm_num

def root10Plan : Plan where
  order := fun r => min 10
    (if r < 10 then 0 else if r < 11 then 3 else if r < 13 then 5 else
     if r < 15 then 6 else if r < 19 then 7 else if r < 29 then 8 else
     if r < 66 then 9 else if r < 65537 then 10 else 5)
  poleK := 7
  split := 3267667250707781028 / 1000000000000000000
  order_le := fun _ => min_le_left _ _
  poleLo := by decide
  poleHi := by decide
  split_ge := by norm_num

def root13Plan : Plan where
  order := fun r => min 10
    (if r < 13 then 0 else if r < 14 then 1 else if r < 15 then 3 else
     if r < 16 then 4 else if r < 19 then 5 else if r < 22 then 6 else
     if r < 28 then 7 else if r < 43 then 8 else if r < 98 then 9 else
     if r < 65537 then 10 else 5)
  poleK := 7
  split := 3932155820944318549 / 1000000000000000000
  order_le := fun _ => min_le_left _ _
  poleLo := by decide
  poleHi := by decide
  split_ge := by norm_num

def linear6Plan : Plan where
  order := fun r => min 10
    (if r < 5 then 0 else if r < 6 then 2 else if r < 7 then 5 else
     if r < 8 then 6 else if r < 10 then 7 else if r < 15 then 8 else
     if r < 32 then 9 else if r < 65537 then 10 else 5)
  poleK := 7
  split := 2377197842642885480 / 1000000000000000000
  order_le := fun _ => min_le_left _ _
  poleLo := by decide
  poleHi := by decide
  split_ge := by norm_num

def linear7Plan : Plan where
  order := fun r => min 10
    (if r < 6 then 0 else if r < 7 then 2 else if r < 8 then 5 else
     if r < 10 then 6 else if r < 12 then 7 else if r < 18 then 8 else
     if r < 40 then 9 else if r < 65537 then 10 else 5)
  poleK := 7
  split := 2600551802005422095 / 1000000000000000000
  order_le := fun _ => min_le_left _ _
  poleLo := by decide
  poleHi := by decide
  split_ge := by norm_num

def Comparison (g : ℕ → ℝ) (N h : ℕ) (p : Plan) (a b : ℝ) : Prop :=
  bill g N (initial h) p ≤ a ∧ penalty (initial h) p ≤ b

def zeta57 (N : ℕ) : Prop :=
  Comparison mangoldt N 57 zeta57Plan (283822/10000) (297575/10000)

def primitive195 (N : ℕ) : Prop :=
  Comparison mangoldt N 195 primitive195Plan (977361/10000) (1004785/10000)

def field51 (N : ℕ) : Prop :=
  Comparison mangoldt N 51 field51Plan (253567/10000) (266817/10000)

def root10 (N : ℕ) : Prop :=
  Comparison rootGrowth N 10 root10Plan (124790/10000) (56246/10000)

def root13 (N : ℕ) : Prop :=
  Comparison rootGrowth N 13 root13Plan (188854/10000) (71751/10000)

def linear6 (N : ℕ) : Prop :=
  Comparison linear N 6 linear6Plan (134394/10000) (35468/10000)

def linear7 (N : ℕ) : Prop :=
  Comparison linear N 7 linear7Plan (179602/10000) (40680/10000)

theorem uniform_of_comparison {g : ℕ → ℝ} {N h : ℕ} {p : Plan} {a b : ℝ}
    (ht : Comparison g N h p a b) (e : EulerData) (d : ℝ) (hd : 0 ≤ d)
    (env : ∀ r : ℕ, 2 ≤ r → |e.coeff r| ≤ d * g r)
    (cap : d * a + (e.pole : ℝ) * b ≤ 611 / 1000 * (e.bias : ℝ)) :
    Uniform e N h := by
  refine ⟨p, ?_⟩
  have hb : bill (fun r => |e.coeff r|) N (initial h) p ≤ d * a := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ht.1 hd)
    unfold bill
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun r hr => ?_
    have hc : 0 ≤ charge (initial h) p r :=
      div_nonneg (cost_nonneg _ _ (p.order_le r)) (by positivity)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (env r (Finset.mem_Icc.mp hr).1) hc
  exact le_trans (add_le_add hb
    (mul_le_mul_of_nonneg_left ht.2 (by positivity : 0 ≤ (e.pole : ℝ)))) cap

open TheEndOfRH

theorem character_env (D : PrimitiveDirichletFactor) (r : ℕ) (_hr : 2 ≤ r) :
    |(Full.character D).coeff r| ≤ 1 * mangoldt r := by
  change |(D.character (r : ZMod D.modulus)).re * ArithmeticFunction.vonMangoldt r| ≤
    1 * ArithmeticFunction.vonMangoldt r
  rw [abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  exact mul_le_mul_of_nonneg_right
    ((Complex.abs_re_le_norm _).trans (D.character.norm_le_one _))
    ArithmeticFunction.vonMangoldt_nonneg

theorem uniform_zeta {N : ℕ} (ht : zeta57 N) (D : PrimitiveDirichletFactor)
    (hq : D.modulus = 1) : Uniform (Full.character D) N 57 := by
  refine uniform_of_comparison ht _ 1 zero_le_one (character_env D) ?_
  norm_num [Full.character, hq]

theorem uniform_primitive {N : ℕ} (ht : primitive195 N) (D : PrimitiveDirichletFactor)
    (hq : 3 ≤ D.modulus) : Uniform (Full.character D) N 195 := by
  refine uniform_of_comparison ht _ 1 zero_le_one (character_env D) ?_
  have hq' : D.modulus ≠ 1 := by omega
  have hb : (160 : ℝ) ≤ (Full.character D).bias := by
    exact_mod_cast (show 160 ≤ (Full.character D).bias by
      change 160 ≤ 32 * (D.modulus + 2)
      omega)
  have hp : (Full.character D).pole = 0 := if_neg hq'
  rw [hp, Nat.cast_zero]
  linarith only [hb]

/-- For the chosen field presentation the stronger arithmetic bounds
remain explicit. The cached linear bound does not imply them. -/
def FieldInputs (x : LiteralDedekindValue) : Prop :=
  ∃ d : ℕ, 2 ≤ d ∧ (Full.fieldRow x).bound = d + 1 ∧
    64 * d ≤ (Full.fieldRow x).bias ∧
    ∀ r : ℕ, 2 ≤ r → |(Full.fieldRow x).coeff r| ≤ (d : ℝ) * mangoldt r

theorem uniform_field {N : ℕ} (ht : field51 N) (x : LiteralDedekindValue)
    (hx : FieldInputs x) : Uniform (Full.fieldRow x) N 51 := by
  obtain ⟨d,hd,_,hb,he⟩ := hx
  refine uniform_of_comparison ht _ d (by positivity) he ?_
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hb' : (64 : ℝ) * d ≤ (Full.fieldRow x).bias := by exact_mod_cast hb
  rw [show (Full.fieldRow x).pole = 1 from rfl, Nat.cast_one]
  linarith only [hd', hb']

theorem uniform_root10 {N : ℕ} (ht : root10 N) (e : EulerData) (d : ℕ)
    (env : ∀ r : ℕ, 2 ≤ r → |e.coeff r| ≤ (d : ℝ) * rootGrowth r)
    (hb : 32 * d ≤ e.bias) (hp : e.pole ≤ d) : Uniform e N 10 := by
  refine uniform_of_comparison ht _ d (by positivity) env ?_
  have hb' : (32 : ℝ) * d ≤ e.bias := by exact_mod_cast hb
  have hp' : (e.pole : ℝ) ≤ d := by exact_mod_cast hp
  linarith only [hb', hp', show (0 : ℝ) ≤ d by positivity]

theorem uniform_root13 {N : ℕ} (ht : root13 N) (e : EulerData) (d : ℕ)
    (env : ∀ r : ℕ, 2 ≤ r → |e.coeff r| ≤ (d : ℝ) * rootGrowth r)
    (hb : 32 * (d + e.pole) ≤ e.bias) : Uniform e N 13 := by
  refine uniform_of_comparison ht _ d (by positivity) env ?_
  have hb' : (32 : ℝ) * ((d : ℝ) + e.pole) ≤ e.bias := by exact_mod_cast hb
  have hp' : (0 : ℝ) ≤ e.pole := by positivity
  linarith only [hb', hp', show (0 : ℝ) ≤ d by positivity]

theorem uniform_linear6 {N : ℕ} (ht : linear6 N) (e : EulerData)
    (he : e.Bounded)
    (hb : 32 * e.bound ≤ e.bias) (hp : e.pole ≤ e.bound) : Uniform e N 6 := by
  refine uniform_of_comparison ht _ e.bound (by positivity) he.2 ?_
  have hb' : (32 : ℝ) * e.bound ≤ e.bias := by exact_mod_cast hb
  have hp' : (e.pole : ℝ) ≤ e.bound := by exact_mod_cast hp
  linarith only [hb', hp', show (0 : ℝ) ≤ e.bound by positivity]

theorem uniform_linear7 {N : ℕ} (ht : linear7 N) (e : EulerData)
    (he : e.Bounded)
    (hb : 32 * (e.bound + e.pole) ≤ e.bias) : Uniform e N 7 := by
  refine uniform_of_comparison ht _ e.bound (by positivity) he.2 ?_
  have hb' : (32 : ℝ) * ((e.bound : ℝ) + e.pole) ≤ e.bias := by exact_mod_cast hb
  have hp' : (0 : ℝ) ≤ e.pole := by positivity
  linarith only [hb', hp', show (0 : ℝ) ≤ e.bound by positivity]

end URHConditional.S01Core.SignStarts
end
