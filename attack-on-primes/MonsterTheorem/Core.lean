import Mathlib.NumberTheory.LucasLehmer
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic

/-!
# Core of MONSTER_THEOREM

This module contains exactly the trace-iterate algebra, finite-field seed
cardinality, generic full-fibre degree bound, and the public polynomial
lower-bound theorem.  The later circuit and sharpness consequences live in
`MonsterTheorem` and are not dependencies of the public root.

The theorem assumes primality only for the selected Mersenne modulus. It does
not claim that every Mersenne number is prime. Prepared source is not a native
work pass or final certification.
-/

set_option autoImplicit false
noncomputable section

open Polynomial

namespace MonsterTheorem

/-- Zero-based trace depth: k corresponds to the order 2^(k+2). -/
def traceIter {R : Type*} [Ring R] (c : R) : ℕ → R
  | 0 => c
  | k + 1 => traceIter c k ^ 2 - 2

theorem traceIter_add {R : Type*} [Ring R] (c : R) (i j : ℕ) :
    traceIter c (i + j) = traceIter (traceIter c i) j := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [Nat.add_succ, traceIter, ih]

theorem map_traceIter {R S : Type*} [Ring R] [Ring S]
    (f : R →+* S) (c : R) (k : ℕ) :
    f (traceIter c k) = traceIter (f c) k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [traceIter, map_sub, map_pow, map_ofNat, ih]

theorem eval_traceIter {K : Type*} [Field K] (F : K[X]) (k : ℕ) (x : K) :
    (traceIter F k).eval x = traceIter (F.eval x) k := by
  exact map_traceIter (Polynomial.evalRingHom x) F k

theorem degree_traceIter {K : Type*} [Field K] (F : K[X]) (k : ℕ) :
    (traceIter F k).natDegree = 2 ^ k * F.natDegree := by
  induction k with
  | zero => simp [traceIter]
  | succ k ih =>
    rw [traceIter, show (2 : K[X]) = C (2 : K) by simp,
      Polynomial.natDegree_sub_C, Polynomial.natDegree_pow, ih, Nat.pow_succ]
    ring

theorem degree_seedPolynomial {K : Type*} [Field K] (k : ℕ) :
    (traceIter (X : K[X]) k).natDegree = 2 ^ k := by
  rw [degree_traceIter, Polynomial.natDegree_X, mul_one]

private theorem seedPolynomial_ne_zero {K : Type*} [Field K] (k : ℕ) :
    traceIter (X : K[X]) k ≠ 0 :=
  Polynomial.ne_zero_of_natDegree_gt (n := 0) (by rw [degree_seedPolynomial]; positivity)

noncomputable def seedSet (K : Type*) [Field K] (k : ℕ) : Finset K := by
  classical
  exact (traceIter (X : K[X]) k).roots.toFinset

theorem mem_seedSet {K : Type*} [Field K] {k : ℕ} {x : K} :
    x ∈ seedSet K k ↔ traceIter x k = 0 := by
  classical
  unfold seedSet
  rw [Multiset.mem_toFinset, Polynomial.mem_roots (seedPolynomial_ne_zero k)]
  change (traceIter (X : K[X]) k).eval x = 0 ↔ _
  rw [eval_traceIter, Polynomial.eval_X]

/-- At most the degree many successful inputs, even for partial conversion. -/
theorem card_successful_inputs_le {K : Type*} [Field K]
    (F : K[X]) (hF : 0 < F.natDegree) (k : ℕ) (S : Finset K)
    (hS : ∀ x ∈ S, traceIter (F.eval x) k = 0) :
    S.card ≤ 2 ^ k * F.natDegree := by
  classical
  have hn : traceIter F k ≠ 0 :=
    Polynomial.ne_zero_of_natDegree_gt (n := 0) (by rw [degree_traceIter]; positivity)
  have hs : S.val ⊆ (traceIter F k).roots := by
    intro x hx
    apply (Polynomial.mem_roots hn).mpr
    change (traceIter F k).eval x = 0
    rw [eval_traceIter]
    exact hS x (by simpa using hx)
  rw [← degree_traceIter F k]
  exact Polynomial.card_le_degree_of_subset_roots hs

theorem seedSet_card_upper {K : Type*} [Field K] (k : ℕ) :
    (seedSet K k).card ≤ 2 ^ k := by
  have h := card_successful_inputs_le (X : K[X]) (by simp) k (seedSet K k)
    (fun x hx => by simpa only [Polynomial.eval_X] using mem_seedSet.mp hx)
  simpa only [Polynomial.natDegree_X, mul_one] using h

/-- Reciprocal pairs turn the trace iterate into exponent doubling. -/
theorem traceIter_pair {K : Type*} [Field K] {u v : K}
    (huv : u * v = 1) (k : ℕ) :
    traceIter (u + v) k = u ^ (2 ^ k) + v ^ (2 ^ k) := by
  induction k with
  | zero => simp [traceIter]
  | succ k ih =>
    rw [traceIter, ih]
    have hm : u ^ (2 ^ k) * v ^ (2 ^ k) = 1 := by
      rw [← mul_pow, huv, one_pow]
    calc
      (u ^ (2 ^ k) + v ^ (2 ^ k)) ^ 2 - 2 =
          (u ^ (2 ^ k)) ^ 2 + (v ^ (2 ^ k)) ^ 2 +
            2 * (u ^ (2 ^ k) * v ^ (2 ^ k)) - 2 := by ring
      _ = (u ^ (2 ^ k)) ^ 2 + (v ^ (2 ^ k)) ^ 2 := by rw [hm]; ring
      _ = u ^ (2 ^ (k + 1)) + v ^ (2 ^ (k + 1)) := by
        rw [← pow_mul, ← pow_mul, Nat.pow_succ]

private theorem trace_zero {K : Type*} [Field K] {u v : K}
    (huv : u * v = 1) (k : ℕ) (hneg : u ^ (2 ^ (k + 1)) = -1) :
    traceIter (u + v) k = 0 := by
  have hu : u ≠ 0 := by
    intro h
    rw [h, zero_mul] at huv
    exact zero_ne_one huv
  rw [traceIter_pair huv]
  have hpow : (2 : ℕ) ^ k + 2 ^ k = 2 ^ (k + 1) := by
    rw [Nat.pow_succ]
    omega
  have hz : u ^ (2 ^ k) * (u ^ (2 ^ k) + v ^ (2 ^ k)) = 0 := by
    rw [mul_add, ← pow_add, ← mul_pow, huv, one_pow, hpow, hneg]
    ring
  exact (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ hu)

private theorem reciprocal_trace_eq {K : Type*} [Field K] {u v a b : K}
    (huv : u * v = 1) (hab : a * b = 1) (hs : u + v = a + b) :
    u = a ∨ u = b := by
  have hz : (u - a) * (u - b) = 0 := by
    calc
      (u - a) * (u - b) = u * (u - (a + b)) + a * b := by ring
      _ = -(u * v) + 1 := by rw [← hs, hab]; ring
      _ = 0 := by rw [huv]; ring
  rcases mul_eq_zero.mp hz with h | h
  · exact Or.inl (sub_eq_zero.mp h)
  · exact Or.inr (sub_eq_zero.mp h)

/-- Frobenius-fixed elements descend through the prime subfield. -/
private theorem fixed_in_base {q : ℕ} [Fact q.Prime]
    (x : AlgebraicClosure (ZMod q)) (hx : x ^ q = x) :
    ∃ c : ZMod q, algebraMap (ZMod q) (AlgebraicClosure (ZMod q)) c = x := by
  let K := AlgebraicClosure (ZMod q)
  have hm : x ∈ (⊥ : Subfield K) :=
    (Subfield.mem_bot_iff_pow_eq_self K q).mpr hx
  obtain ⟨z, hz⟩ := (mem_bot_iff_intCast q K).mp hm
  refine ⟨(z : ZMod q), ?_⟩
  rw [map_intCast]
  exact hz

/-- Exact seed cardinality without assuming a root-count axiom. An
explicit set of primitive-root traces indexed by `Fin (2^k)` descends to
the prime field; distinctness follows from the quadratic trace fibre. -/
theorem seedSet_card_of_torus {q k : ℕ} [Fact q.Prime]
    (hq_gt : 2 < q) (hdvd : 2 ^ (k + 2) ∣ q + 1) :
    (seedSet (ZMod q) k).card = 2 ^ k := by
  classical
  let K := AlgebraicClosure (ZMod q)
  let f : ZMod q →+* K := algebraMap _ _
  let B : ℕ := 2 ^ k
  let H : ℕ := 2 ^ (k + 1)
  let M : ℕ := 2 ^ (k + 2)
  have hB : 0 < B := by dsimp [B]; positivity
  have hH : H = 2 * B := by dsimp [H, B]; rw [Nat.pow_succ]; omega
  have hM : M = 2 * H := by dsimp [M, H]; rw [Nat.pow_succ]; omega
  have hHpos : 0 < H := by omega
  have htwo : (2 : K) ≠ 0 := by
    intro hz
    have hd : q ∣ 2 := (CharP.cast_eq_zero_iff K q 2).mp (by simpa using hz)
    exact (not_le_of_gt hq_gt) (Nat.le_of_dvd (by decide : 0 < 2) hd)
  have hsign : (-1 : K) ≠ 1 := by
    intro he
    apply htwo
    linear_combination -he
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : K) hHpos
  have hζM : ζ ^ M = 1 := by
    calc
      ζ ^ M = ζ ^ (H * 2) := by rw [hM, Nat.mul_comm H 2]
      _ = (ζ ^ H) ^ 2 := pow_mul ζ H 2
      _ = 1 := by rw [hζ]; simp
  have horder : orderOf ζ = M := by
    dsimp [M]
    apply Nat.eq_prime_pow_of_dvd_least_prime_pow (k := k + 1) Nat.prime_two
    · intro hd
      exact hsign (hζ.symm.trans (orderOf_dvd_iff_pow_eq_one.mp hd))
    · exact orderOf_dvd_iff_pow_eq_one.mpr hζM
  have hprim : IsPrimitiveRoot ζ M := IsPrimitiveRoot.iff_orderOf.mpr horder
  have hζq : ζ ^ (q + 1) = 1 := (hprim.pow_eq_one_iff_dvd (q + 1)).mpr hdvd
  let a (i : Fin B) : ℕ := 2 * i.val + 1
  let b (i : Fin B) : ℕ := M - a i
  have ha (i : Fin B) : 0 < a i ∧ a i < H := by
    have hi := i.isLt
    dsimp [a]
    omega
  have hb (i : Fin B) : H < b i ∧ b i < M := by
    have hi := ha i
    dsimp [b]
    omega
  have hab (i : Fin B) : a i + b i = M := by
    have hi := ha i
    dsimp [b]
    omega
  let u (i : Fin B) : K := ζ ^ a i
  let v (i : Fin B) : K := ζ ^ b i
  let tr (i : Fin B) : K := u i + v i
  have huv (i : Fin B) : u i * v i = 1 := by
    dsimp [u, v]
    rw [← pow_add, hab, hζM]
  have hu (i : Fin B) : u i ≠ 0 := by
    intro h
    have hh := huv i
    rw [h, zero_mul] at hh
    exact zero_ne_one hh
  have hv (i : Fin B) : v i ≠ 0 := by
    intro h
    have hh := huv i
    rw [h, mul_zero] at hh
    exact zero_ne_one hh
  have hhalf (i : Fin B) : u i ^ H = -1 := by
    calc
      u i ^ H = ζ ^ (a i * H) := (pow_mul ζ (a i) H).symm
      _ = ζ ^ (H * a i) := by rw [Nat.mul_comm (a i) H]
      _ = (ζ ^ H) ^ a i := pow_mul ζ H (a i)
      _ = -1 := by rw [hζ]; simp [a, pow_add, pow_mul]
  have hseed (i : Fin B) : traceIter (tr i) k = 0 :=
    trace_zero (huv i) k (hhalf i)
  have huq (i : Fin B) : u i ^ q = v i := by
    apply mul_right_cancel₀ (hu i)
    calc
      u i ^ q * u i = u i ^ (q + 1) := (pow_succ _ _).symm
      _ = ζ ^ (a i * (q + 1)) := (pow_mul ζ (a i) (q + 1)).symm
      _ = ζ ^ ((q + 1) * a i) := by rw [Nat.mul_comm (a i) (q + 1)]
      _ = (ζ ^ (q + 1)) ^ a i := pow_mul ζ (q + 1) (a i)
      _ = 1 := by rw [hζq, one_pow]
      _ = v i * u i := by rw [mul_comm, huv]
  have hvq (i : Fin B) : v i ^ q = u i := by
    apply mul_right_cancel₀ (hv i)
    calc
      v i ^ q * v i = v i ^ (q + 1) := (pow_succ _ _).symm
      _ = ζ ^ (b i * (q + 1)) := (pow_mul ζ (b i) (q + 1)).symm
      _ = ζ ^ ((q + 1) * b i) := by rw [Nat.mul_comm (b i) (q + 1)]
      _ = (ζ ^ (q + 1)) ^ b i := pow_mul ζ (q + 1) (b i)
      _ = 1 := by rw [hζq, one_pow]
      _ = u i * v i := (huv i).symm
  have hfixed (i : Fin B) : tr i ^ q = tr i := by
    dsimp [tr]
    rw [add_pow_expChar, huq, hvq, add_comm]
  have hinj : Function.Injective tr := by
    intro i j hij
    change u i + v i = u j + v j at hij
    rcases reciprocal_trace_eq (huv i) (huv j) hij with he | he
    · have hia := (ha i).2
      have hja := (ha j).2
      have h := hprim.pow_inj (show a i < M by omega) (show a j < M by omega) he
      apply Fin.ext
      dsimp [a] at h
      omega
    · have hia := (ha i).2
      have hjb := hb j
      have h := hprim.pow_inj (show a i < M by omega) hjb.2 he
      omega
  have hdesc : ∀ i : Fin B, ∃ c : ZMod q, f c = tr i :=
    fun i => fixed_in_base (tr i) (hfixed i)
  choose c hc using hdesc
  have hcinj : Function.Injective c := by
    intro i j he
    apply hinj
    rw [← hc i, ← hc j, he]
  have hmem (i : Fin B) : c i ∈ seedSet (ZMod q) k := by
    apply mem_seedSet.mpr
    apply f.injective
    rw [map_traceIter, hc i, hseed i, map_zero]
  let S : Finset (ZMod q) := (Finset.univ : Finset (Fin B)).image c
  have hsub : S ⊆ seedSet (ZMod q) k := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (show x ∈ Finset.univ.image c from hx)
    exact hmem i
  have hS : S.card = B := by
    dsimp [S]
    rw [Finset.card_image_of_injective _ hcinj, Finset.card_univ, Fintype.card_fin]
  have hlow := Finset.card_le_card hsub
  rw [hS] at hlow
  exact le_antisymm (seedSet_card_upper k) hlow

/-- Exact finite-field seed count at every admissible Mersenne depth. -/
theorem mersenne_seedSet_card {p r : ℕ} [Fact (mersenne p).Prime]
    (h3 : 3 ≤ p) (hr : 2 ≤ r) (hrp : r ≤ p) :
    (seedSet (ZMod (mersenne p)) (r - 2)).card = 2 ^ (r - 2) := by
  have hq_gt : 2 < mersenne p := by
    have h := mersenne_le_mersenne.mpr h3
    have hsmall : mersenne 3 = 7 := by decide
    rw [hsmall] at h
    omega
  apply seedSet_card_of_torus hq_gt
  rw [show r - 2 + 2 = r by omega, succ_mersenne]
  exact ⟨2 ^ (p - r), by rw [← pow_add]; congr 1; omega⟩

/-- Generic root-count lower bound for conversion from a full source fibre. -/
theorem degree_lower_of_full_fibre {K : Type*} [Field K]
    {k n : ℕ} (hnk : n ≤ k) (hcard : (seedSet K k).card = 2 ^ k)
    (F : K[X]) (hF : 0 < F.natDegree)
    (hmap : ∀ x : K, traceIter x k = 0 → traceIter (F.eval x) n = 0) :
    2 ^ (k - n) ≤ F.natDegree := by
  have h := card_successful_inputs_le F hF n (seedSet K k)
    (fun x hx => hmap x (mem_seedSet.mp hx))
  rw [hcard, show (2 : ℕ) ^ k = 2 ^ n * 2 ^ (k - n) by
    rw [← pow_add]; congr 1; omega] at h
  exact Nat.le_of_mul_le_mul_left h (by positivity)

/-- Division-free single-input polynomial conversion optimality.
The theorem itself has no assumed root count or circuit complexity premise. -/
theorem MONSTER_THEOREM {p r : ℕ} [Fact (mersenne p).Prime]
    (h3 : 3 ≤ p) (hr : 2 ≤ r) (hrp : r ≤ p)
    (F : (ZMod (mersenne p))[X]) (hF : 0 < F.natDegree)
    (hmap : ∀ x : ZMod (mersenne p), traceIter x (p - 2) = 0 →
      traceIter (F.eval x) (r - 2) = 0) :
    2 ^ (p - r) ≤ F.natDegree := by
  have h := degree_lower_of_full_fibre (K := ZMod (mersenne p))
    (k := p - 2) (n := r - 2) (by omega)
    (mersenne_seedSet_card h3 (by omega : 2 ≤ p) le_rfl) F hF hmap
  rwa [show p - 2 - (r - 2) = p - r by omega] at h

end MonsterTheorem
