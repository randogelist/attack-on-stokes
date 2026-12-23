# PreLean pass 13 — O02 full field row and common-compositum analysis

## Target

Derive the frozen O02 input from the sole conjectural premise:

    CX_GIGA_GP Wstar -> GALOIS_DEDEKIND_RH

with O01 supplied by standard number-field background, not as another
conjectural input.

## 1. Better receiver target: FieldFourth

`URHO02Riesz.Spine.Compare` defines

    fieldLambda_K(n) = Re (LSeries.logMul (fieldRow K) n)

and

    FieldFourth(K,a):
      (m^4)/2 - C*(m^4)^a <= riesz(fieldLambda_K,m^4)

for all sufficiently large m.

For every Galois number field K and a>1/2, the existing unconditional
theorem `riesz_discard` bounds the difference between the full logarithmic
Euler row and the completely-split prime row by O(N^a). Consequently

    FieldFourth(K,a) <-> FourthAt(K,a).

This is a real target reduction: the GIGA comparison should first address
the full prime-power Euler coefficients, and only then use the existing
discard theorem to recover the exact frozen O02 split-prime predicate.

## 2. Cofinal common-compositum tower is available on paper

Let L_1,L_2,... enumerate finite Galois extensions of Q, with every finite
number field contained in some L_i after taking its Galois closure. Let
E_j be the quadratic/cyclotomic CM field attached to the j-th GIGA datum.
Define

    K_j = L_1 ... L_j E_1 ... E_j.

Then each K_j/Q is finite Galois, K_j embeds into K_(j+1), every E_j
embeds into K_j, and every finite number field embeds into some K_j.

This removes the earlier false choice between using only abelian GIGA
fields and retaining a genuinely cofinal all-field tower. The common
compositum is a valid tower construction in principle.

## 3. Crucial Frobenius-order obstruction

An embedding E_j -> K_j does NOT make a prime split completely in K_j
merely because it splits completely in E_j.

For an unramified rational prime p which splits completely in E_j, its
Frobenius element in Gal(K_j/Q) restricts trivially to E_j. Therefore it
lies in Gal(K_j/E_j), and its order f divides [K_j:E_j].

In the full Dedekind logarithmic Euler row, the prime ideals above p then
first contribute at the rational prime-power index p^f, not at p, unless
f=1. More precisely, for unramified p with residue degree f in K_j,
there are [K_j:Q]/f prime ideals above p; at index p^(f r), each contributes
the PlaceLog weight 1/r, and multiplication by log(p^(f r)) gives total

    [K_j:Q] * log p

at that index.

Thus the full field row does retain the GIGA-selected prime, but at
prime-power indices p^(f r). This is the correct bridge object to study.

However, this observation alone does NOT yield the FieldFourth main term.
For f>1, the first index is p^f, so primes p up to N contribute only when
p <= N^(1/f). A sparse selected-prime window, or even a positive-density
set in the E_j splitting class without a suitable uniform f=1 condition,
does not automatically provide Riesz mass of order N/2.

To obtain the required main term, one must prove one of:

1. the selected GIGA primes split completely in the whole K_j (so f=1);
2. a quantitative distribution of Frobenius orders f=1 with enough
   weighted mass; or
3. a direct lower bound for the full fieldLambda_Kj Riesz sum which
   uses all the p^(f r) contributions and proves the correct N/2 main term.

An embedding E_j -> K_j and the congruence p=1 mod M_omega^2 prove none
of these by themselves.

## 4. New Lean receiver adapter

`URHGIGAPreLean/GIGAFieldFourthBridge.lean` defines
`GIGAFieldFourthEncoding` with:

- a cofinal set of tower stages;
- the actual GIGA CM-field embedding into each such stage;
- the exact native fixed-scalar certificate;
- a `fieldFourthTransfer` target for the full `fieldLambda` Riesz sum.

`splitFourth_of_CX_fieldFourth` then uses the existing
`fourth_of_fieldFourth` theorem, and
`galoisDedekind_of_CX_fieldFourth` reuses the frozen O02 receiver.

This replaces the older direct `FourthAt` contract with the analytically
better-aligned `FieldFourth` contract. The field-row transfer remains the
substantive open theorem; it is not hidden in the final receiver.

## 5. Exact next derivation

For each stage K_j and its GIGA subfield E_j:

1. Prove the unramified Frobenius-order statement and identify the
   corresponding prime-ideal powers in `PlaceLog.coeff`.
2. Define the GIGA-to-field prime-power readout with exact multiplicities
   `[K_j:Q]/f` and the `1/r` place-power weights.
3. Prove a lower bound for the Riesz sum of this readout at N=m^4.
4. Determine whether the GIGA selected-prime theorem supplies enough
   primes for a linear main term. One prime per logarithmic/fourth-power
   window is not enough by itself.
5. If not, strengthen the input used from CX_GIGA_GP to a uniform
   all-prime/table statement already entailed by its exact quantifiers,
   without adding a split-prime conjecture.
6. Apply `FieldFourth` -> `FourthAt` -> `CX_PNT_SPLIT_FOURTH` ->
   `GALOIS_DEDEKIND_RH`.

## Status

- `FieldFourth` target reduction: existing theorem, reusable.
- Common-compositum cofinal tower: standard on-paper construction.
- Prime-power contribution for p split in E_j: identified exactly.
- Full Riesz main-term lower bound for K_j from GIGA: WX/O02 open.
- No assumption of splitting in K_j is inserted.
- No new Lean build or kernel verification.
- No O02 or URH closure claimed.