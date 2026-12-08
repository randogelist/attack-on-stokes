import Mathlib.NumberTheory.LucasLehmer
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic

/-!
# MONSTER_THEOREM: sharp polynomial seed-conversion lower bound

Independent of the shortened-verifier harness and of any selected record.
For an odd prime modulus q with 2^(k+2) dividing q+1, the roots of the
k-fold trace iterate are exactly 2^k distinct elements of ZMod q.
For q = mersenne p, this applies to every depth up to p.

A positive-degree polynomial mapping the entire depth-p fibre into the
depth-r fibre has degree at least 2^(p-r). Consequently a division-free
single-input arithmetic circuit has multiplication depth at least p-r,
and at least that many multiplication gates. The iterate itself attains
the bound. Constants and single-selected-seed algorithms are excluded.

This is not a lower bound for arbitrary integer algorithms, rational
circuits, branching, one selected input, or modulus-specific seed search.

STATUS: static source candidate. No compilation or certification claimed.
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

/-- The Frobenius-fixed elements of the algebraic closure are precisely
the image of ZMod q. The root count proof makes descent explicit. -/
private theorem fixed_in_base {q : ℕ} [Fact q.Prime]
    (x : AlgebraicClosure (ZMod q)) (hx : x ^ q = x) :
    ∃ c : ZMod q, algebraMap (ZMod q) (AlgebraicClosure (ZMod q)) c = x := by
  classical
  let K := AlgebraicClosure (ZMod q)
  let f : ZMod q →+* K := algebraMap _ _
  let S : Finset K := (Finset.univ : Finset (ZMod q)).image f
  let P : K[X] := X ^ q - X
  have hq : q.Prime := Fact.out
  have hP : P ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero K hq.one_lt
  have hdeg : P.natDegree = q := FiniteField.X_pow_card_sub_X_natDegree_eq K hq.one_lt
  have hcard : S.card = q := by
    dsimp [S]
    rw [Finset.card_image_of_injective _ f.injective, Finset.card_univ, ZMod.card]
  have hroots : ∀ y ∈ S, P.eval y = 0 := by
    intro y hy
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp (show y ∈ Finset.univ.image f from hy)
    have h : (f c) ^ q = f c := by rw [← map_pow, ZMod.pow_card]
    simp [P, h]
  have heq : P.roots = S.val :=
    Polynomial.roots_eq_of_natDegree_le_card_of_ne_zero hroots (by rw [hdeg, hcard]) hP
  have hm : x ∈ P.roots :=
    (Polynomial.mem_roots hP).mpr (by change P.eval x = 0; simp [P, hx])
  rw [heq] at hm
  have hs : x ∈ S := by simpa using hm
  obtain ⟨c, _, hc⟩ := Finset.mem_image.mp (show x ∈ Finset.univ.image f from hs)
  exact ⟨c, hc⟩

/-- Exact seed cardinality without assuming a root-count axiom. An
explicit set of primitive-root traces indexed by Fin (2^k) descends to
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
      ζ ^ M = (ζ ^ H) ^ 2 := by rw [← pow_mul, hM, Nat.mul_comm H 2]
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
    dsimp [u]
    rw [← pow_mul, Nat.mul_comm (a i) H, pow_mul, hζ]
    simp [a, pow_add, pow_mul]
  have hseed (i : Fin B) : traceIter (tr i) k = 0 :=
    trace_zero (huv i) k (hhalf i)
  have huq (i : Fin B) : u i ^ q = v i := by
    apply mul_right_cancel₀ (hu i)
    calc
      u i ^ q * u i = u i ^ (q + 1) := (pow_succ _ _).symm
      _ = 1 := by
        dsimp [u]
        rw [← pow_mul, Nat.mul_comm (a i) (q + 1), pow_mul, hζq, one_pow]
      _ = v i * u i := by rw [mul_comm, huv]
  have hvq (i : Fin B) : v i ^ q = u i := by
    apply mul_right_cancel₀ (hv i)
    calc
      v i ^ q * v i = v i ^ (q + 1) := (pow_succ _ _).symm
      _ = 1 := by
        dsimp [v]
        rw [← pow_mul, Nat.mul_comm (b i) (q + 1), pow_mul, hζq, one_pow]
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

/-- The nonconstant iterate attains the exact minimum degree. -/
theorem optimal_polynomial {K : Type*} [Field K] {k n : ℕ} (hnk : n ≤ k) :
    ∃ F : K[X], F.natDegree = 2 ^ (k - n) ∧
      (∀ x : K, traceIter x k = 0 → traceIter (F.eval x) n = 0) := by
  refine ⟨traceIter (X : K[X]) (k - n), degree_seedPolynomial _, ?_⟩
  intro x hx
  rw [eval_traceIter, Polynomial.eval_X, ← traceIter_add,
    show k - n + n = k by omega]
  exact hx

/-- Expression syntax models arithmetic circuit unfolding. Depth measures
multiplications on the longest path; it does not double-count DAG sharing.
Any straight-line circuit with s multiplication gates has depth ≤ s. -/
inductive Circuit (K : Type*) where
  | input : Circuit K
  | constant : K → Circuit K
  | add : Circuit K → Circuit K → Circuit K
  | sub : Circuit K → Circuit K → Circuit K
  | mul : Circuit K → Circuit K → Circuit K

namespace Circuit

def polynomial {K : Type*} [Field K] : Circuit K → K[X]
  | input => X
  | constant a => C a
  | add a b => polynomial a + polynomial b
  | sub a b => polynomial a - polynomial b
  | mul a b => polynomial a * polynomial b

def mulDepth {K : Type*} : Circuit K → ℕ
  | input => 0
  | constant _ => 0
  | add a b => max (mulDepth a) (mulDepth b)
  | sub a b => max (mulDepth a) (mulDepth b)
  | mul a b => max (mulDepth a) (mulDepth b) + 1

private theorem pow_mono {a b : ℕ} (h : a ≤ b) :
    (2 : ℕ) ^ a ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) h

theorem degree_le {K : Type*} [Field K] (c : Circuit K) :
    c.polynomial.natDegree ≤ 2 ^ c.mulDepth := by
  induction c with
  | input => simp [polynomial, mulDepth]
  | constant a => simp [polynomial, mulDepth]
  | add a b ha hb =>
    change (a.polynomial + b.polynomial).natDegree ≤ 2 ^ max a.mulDepth b.mulDepth
    exact (Polynomial.natDegree_add_le _ _).trans
      (max_le (ha.trans (pow_mono (le_max_left _ _)))
        (hb.trans (pow_mono (le_max_right _ _))))
  | sub a b ha hb =>
    change (a.polynomial - b.polynomial).natDegree ≤ 2 ^ max a.mulDepth b.mulDepth
    exact (Polynomial.natDegree_sub_le _ _).trans
      (max_le (ha.trans (pow_mono (le_max_left _ _)))
        (hb.trans (pow_mono (le_max_right _ _))))
  | mul a b ha hb =>
    change (a.polynomial * b.polynomial).natDegree ≤ 2 ^ (max a.mulDepth b.mulDepth + 1)
    have h1 := ha.trans (pow_mono (le_max_left a.mulDepth b.mulDepth))
    have h2 := hb.trans (pow_mono (le_max_right a.mulDepth b.mulDepth))
    have h3 := Polynomial.natDegree_mul_le (p := a.polynomial) (q := b.polynomial)
    rw [Nat.pow_succ]
    omega

/-- Repeated squaring is represented with equal subexpressions, so this
has depth k and can be evaluated with k multiplications using sharing. -/
def iterate {K : Type*} [Field K] : ℕ → Circuit K
  | 0 => input
  | k + 1 => sub (mul (iterate k) (iterate k)) (constant 2)

theorem iterate_depth {K : Type*} [Field K] (k : ℕ) :
    (iterate (K := K) k).mulDepth = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [iterate, mulDepth, ih]

theorem iterate_polynomial {K : Type*} [Field K] (k : ℕ) :
    (iterate (K := K) k).polynomial = traceIter (X : K[X]) k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [iterate, polynomial, traceIter, ih, pow_two]

end Circuit

theorem MONSTER_THEOREM_CIRCUIT {p r : ℕ} [Fact (mersenne p).Prime]
    (h3 : 3 ≤ p) (hr : 2 ≤ r) (hrp : r ≤ p)
    (c : Circuit (ZMod (mersenne p))) (hF : 0 < c.polynomial.natDegree)
    (hmap : ∀ x : ZMod (mersenne p), traceIter x (p - 2) = 0 →
      traceIter (c.polynomial.eval x) (r - 2) = 0) :
    p - r ≤ c.mulDepth := by
  have h := (MONSTER_THEOREM h3 hr hrp c.polynomial hF hmap).trans c.degree_le
  by_contra! hlt
  exact (not_le_of_gt (Nat.pow_lt_pow_right (by decide : 1 < 2) hlt)) h

/-- Sharpness and lower bound in one statement, in multiplication depth. -/
theorem MONSTER_THEOREM_SHARP {p r : ℕ} [Fact (mersenne p).Prime]
    (h3 : 3 ≤ p) (hr : 2 ≤ r) (hrp : r ≤ p) :
    (∀ c : Circuit (ZMod (mersenne p)), 0 < c.polynomial.natDegree →
      (∀ x : ZMod (mersenne p), traceIter x (p - 2) = 0 →
        traceIter (c.polynomial.eval x) (r - 2) = 0) →
      p - r ≤ c.mulDepth) ∧
    (∃ c : Circuit (ZMod (mersenne p)),
      c.mulDepth = p - r ∧ 0 < c.polynomial.natDegree ∧
      ∀ x : ZMod (mersenne p), traceIter x (p - 2) = 0 →
        traceIter (c.polynomial.eval x) (r - 2) = 0) := by
  refine ⟨fun c hF hmap => MONSTER_THEOREM_CIRCUIT h3 hr hrp c hF hmap, ?_⟩
  refine ⟨Circuit.iterate (p - r), Circuit.iterate_depth _, ?_, ?_⟩
  · rw [Circuit.iterate_polynomial, degree_seedPolynomial]
    positivity
  · intro x hx
    rw [Circuit.iterate_polynomial, eval_traceIter, Polynomial.eval_X,
      ← traceIter_add, show p - r + (r - 2) = p - 2 by omega]
    exact hx

/-- Quantitative version: any finite set of successful inputs of a
positive-degree polynomial circuit is bounded by the combined depth. -/
theorem partial_circuit_bound {K : Type*} [Field K]
    (c : Circuit K) (hF : 0 < c.polynomial.natDegree)
    (n : ℕ) (S : Finset K)
    (hS : ∀ x ∈ S, traceIter (c.polynomial.eval x) n = 0) :
    S.card ≤ 2 ^ (n + c.mulDepth) := by
  calc
    S.card ≤ 2 ^ n * c.polynomial.natDegree :=
      card_successful_inputs_le c.polynomial hF n S hS
    _ ≤ 2 ^ n * 2 ^ c.mulDepth :=
      Nat.mul_le_mul_left _ (Circuit.degree_le c)
    _ = 2 ^ (n + c.mulDepth) := (pow_add 2 n c.mulDepth).symm

/-- The combined conversion and verification depth cannot improve on
p-2 for the universal positive-degree polynomial conversion model. -/
theorem MONSTER_THEOREM_TOTAL_DEPTH {p r : ℕ} [Fact (mersenne p).Prime]
    (h3 : 3 ≤ p) (hr : 2 ≤ r) (hrp : r ≤ p)
    (c : Circuit (ZMod (mersenne p))) (hF : 0 < c.polynomial.natDegree)
    (hmap : ∀ x : ZMod (mersenne p), traceIter x (p - 2) = 0 →
      traceIter (c.polynomial.eval x) (r - 2) = 0) :
    p - 2 ≤ c.mulDepth + (r - 2) := by
  have h := MONSTER_THEOREM_CIRCUIT h3 hr hrp c hF hmap
  omega

/-- If the circuit saves b multiplication layers relative to p-r,
then its number of successful full-depth seeds, multiplied by 2^b,
cannot exceed the full seed count. This does not assume randomness. -/
theorem MONSTER_THEOREM_PARTIAL_CIRCUIT {p r : ℕ} [Fact (mersenne p).Prime]
    (h3 : 3 ≤ p) (hr : 2 ≤ r) (hrp : r ≤ p)
    (c : Circuit (ZMod (mersenne p))) (hF : 0 < c.polynomial.natDegree)
    (S : Finset (ZMod (mersenne p)))
    (hS : ∀ x ∈ S, traceIter (c.polynomial.eval x) (r - 2) = 0)
    (hd : c.mulDepth ≤ p - r) :
    S.card * 2 ^ (p - r - c.mulDepth) ≤
      (seedSet (ZMod (mersenne p)) (p - 2)).card := by
  rw [mersenne_seedSet_card h3 (by omega : 2 ≤ p) le_rfl]
  calc
    S.card * 2 ^ (p - r - c.mulDepth) ≤
        2 ^ (r - 2 + c.mulDepth) * 2 ^ (p - r - c.mulDepth) :=
      Nat.mul_le_mul_right _ (partial_circuit_bound c hF (r - 2) S hS)
    _ = 2 ^ (p - 2) := by
      rw [← pow_add]
      congr 1
      omega

end MonsterTheorem
