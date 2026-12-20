# URH through the existing arithmetic modules

The [entry module](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHInfrastructure/main.lean) keeps the target `UNIVERSAL_RH selectedUniversal`. The separate `selected_native` endpoint also returns all thirteen fields of `RHOnlyResults` and the native signed-order conclusion. The [earlier attachment](URH_Project_Attachment.md) remains available.

## Which hypotheses can be supplied?

| Case | Project input | Output | Remaining comparison |
|---|---|---|---|
| A field embedding into a cyclotomic field | Subfield continuation, transport along the image, primitive line theorem | `field_of_embedding` supplies existence and the line law for every continuation | Give the embedding. No general identification of all abelian fields is assumed. |
| A continuation captured by the cyclotomic tower | `WX02.Tower.shared_of_stage` and the literal primitive theorem | `field_of_tower` | Give the continuation and the capture proof, for example via `captured_of_finite` or `captured_of_odd`. |
| Other fields | The existing Euler logarithm `WX03.Descent.row_log`, its support, gamma clearing and W18 pole calculation | `FieldCompletion.object`, `continuation` and `polar` | Supply the entire completed function, its normalization and functional equation, then a test of that object. |
| Alternative field route | `ProjectAttachment.continuation_of_exact` and the omissions theorem | `fields_of_rows` | Prove the line law for the chosen strip family and exhibit one matching row per field outside the embedded sector. |
| Grand character products | `CharacterPresentation.object` and `literal_primitive` | `character_test` | A presentation of the actual marks. On the other objects supply a completion and a test. |
| General Hecke, finite Hecke and motivic sectors | Dirichlet blocks, log or Euler lifts, or `OtherZeros` | `Sector.line` for each of the three represented sectors | Provide one of the corresponding arithmetic identifications per sector. |
| Artin branch | Meromorphic uniqueness and `brauerOfGerms` | `BrauerSamples.orders` and `BrauerSamples.native` | For each native object supply signed factors agreeing on a set accumulating inside the strip. Identify the selected integer orders with the native ones. |

The generic theorems `attached` and `attached_native` take a family parameter. Specializing to the project's selected data invokes `RHAX00_FAMILY_DATA`. A parameterized theorem alone cannot identify any unknown carrier. The direct tagged proof uses the line laws separately. It supplies no general Dedekind-to-Hecke zero cover.

## The principal statistic

[Balance.lean](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHInfrastructure/Spine/Balance.lean) uses two different results.

1. `principal_ordered` composes `literal_primitive`, `DIRICHLET_TO_RIEMANN` and `Xi.moment_match_iff`. It identifies the principal AHVR moment statistic with the xi Euler statistic in the prescribed order of limits. This direction uses the imported Dirichlet theorem. It gives no independent proof of RH.
2. `balance_limits` uses `Xi.moment_reads` directly. Write the finite slope and compact statistic as $S_a(j,X)$ and $T_a(j,N,X)$. Let $M(j,N,X)$ denote the principal AHVR moment statistic. At fixed anchor $j$ the tested number is

$$
b_j\left[(S_a-T_a)-c_j(S_\xi-M)\right].
$$

For a completion satisfying the stated order bound, take the prime cutoff $X$ to infinity first and the support radius $N$ second. The principal contribution tends to zero for every fixed $c_j$. The remaining limit is the existing weighted gap for $a$. The equivalence `balance_iff` uses arbitrarily large anchors, then arbitrarily large radii, then arbitrarily large cutoffs with the displayed expression at most one. A diagonal choice of all three indices would require a separate argument. The principal calculation does not prove that inequality on a new object.

## The field statistic and revision 13

[Fields.lean](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHInfrastructure/Spine/Fields.lean) fixes the cumulative error $E_K$ from `fieldRow K` with a single pole at one. At every rational prime $p$, the new increment formula is

$$
E_K(p)-E_K(p-1)=r_K(p)\log p-1,
$$

where $r_K(p)$ counts prime ideals of norm $p$. This identity includes ramified primes. Subtracting the degree-one increment gives $(r_K(p)-1)\log p$. For an integral primitive generator with minimal polynomial $f$, the identification with $r_f(p)$ at good primes, the exceptional-prime terms and the uniform Laguerre estimate in [Section 89](URH_CONDITIONAL_CLOSURE_B-TIER.txt) are separate steps. The new row formula does not establish (89.3).

### Consequence for Section 89 on paper

Assume the analytic inputs and the coefficient estimates of Sections 88 and 89. Select one monic irreducible integral polynomial $f_K$ defining each field outside the embedded sector, up to isomorphism. The following pointwise condition suffices for the field part of URH.

$
\forall K\text{ outside the sector},\qquad
\liminf_{N\to\infty}\frac{\log(1+|B_N(D(f_K))|)}{N}=0.
$

Here $D$ and $B_N$ have exactly the normalizations of (89.1) and (88.1). To see this, fix $K$ before choosing any subsequence. The principal line law follows from the imported primitive theorem at conductor one. By the degree-one case of the paper estimate, $B_N(A)$ is subexponential on the full sequence. For this fixed polynomial, (89.4) and the coefficient norm bound for $B_N$ give

$
|B_N(t_K)|\le |B_N(D(f_K))|+|B_N(A)|+
 C W_{f_K}(N+d_N),\qquad d_N=m_N^2+m_N.
$

The last term grows at most linearly for fixed $K$. Along the chosen successful subsequence the logarithmic rate of the right side is zero. The ordinary limit in (88.2) forces disk radius one for this field. Reflection gives its strip line law. Transport through field isomorphism preserves the Dirichlet series, and uniqueness identifies all continuations. The embedded fields are handled separately by the subfield argument. No simultaneous good index across fields is needed for this implication.

### Further reduction to independent prime counts

One may test a smaller set. Let $u_K(p)=r_K(p)-1$ and form the rational vector space spanned by these functions on the rational primes, modulo finitely supported functions and the span of $u_E$ for embedded fields $E$. Choose a basis from the generating classes $[u_K]$. Only one defining polynomial for each basis representative needs the pointwise lower-limit test above.

To prove this, write $D(u)$ for the **linear** operation in (89.1) with $u(p)$ in place of $r_f(p)-1$. A finitely supported change in $u$ gives a subexponential sequence. For each fixed prime, after the cutoff first includes it, the varying coefficient comes from the generating function

$
(1-w)^{-2}\exp\left(-5\log(p)\frac{w}{1-w}\right).
$

It is holomorphic on the open unit disk. Cauchy estimates on smaller circles give the assertion, and changing a finite initial segment is harmless. The norm bound in (88.1) preserves this conclusion. Therefore $u_K$ and its polynomial version have interchangeable tests by the good-prime identity in Section 89.

Each successful basis test first gives the line law for its own field by the preceding argument. That line law gives **full-sequence** subexponential growth for its logarithmic derivative coefficients by Cauchy estimates. Subtract the principal row and the error (89.4) to get the same full-sequence bound for $D(u_K)$. The embedded representatives already have this property. Every remaining row is a finite rational combination of these rows up to a finite change. Linearity and the triangle inequality give its full-sequence bound, hence the required test. This order of argument avoids combining unrelated lower-limit subsequences. Conversely the all-field line law gives all the basis tests by exactly the same Cauchy estimate.

This reduction gives no effective enumeration of the basis or proof of its remaining estimates. The uses of (88.2) and (89.4) are paper dependencies outside the submitted Lean result.

## A concrete check

[Literal.lean](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHInfrastructure/Spine/Literal.lean) uses the existing pair model modulo five. For any partition into two pairs with row products $P_0,P_1$ and any $a,b\in\mathbb Z$, `pairs_five` gives

$$
\operatorname{ord}_s(P_0^a P_1^b)=0
\qquad (0<\Re s<1,\ \Re s\ne 1/2).
$$

Negative exponents are allowed. The statement concerns the explicit meromorphic products. Identifying them with particular Artin representations remains a separate arithmetic problem.

## Evidence

| Source | Request | Runner 3 | Build evidence |
|---|---|---|---|
| [`7cef858fdd`](https://github.com/randogelist/attack-on-stokes/commit/7cef858fdd4899f63cdf79bbbc613f0ca6a7e2f7) | [Request](https://github.com/randogelist/test/blob/d5d373f7a22ea069484da3ce5a8e655fc8768918/requests/dai-urh-infrastructure-7cef858fdd-e03.json) | [Job](https://github.com/randogelist/test/actions/runs/50577777062/job/156063969846) | Submitted with explicit single-pole sums and products and simplification of the shifted function in `Fields.lean`. |
| [`79560e3e30`](https://github.com/randogelist/attack-on-stokes/commit/79560e3e30ebfffa68480144ccfeaee914fd9304) | [Request](https://github.com/randogelist/test/blob/b8c3010e2a1ea089bfd8ca0987934b10ce70b5df/requests/dai-urh-infrastructure-79560e3e30-e03.json) | [Job](https://github.com/randogelist/test/actions/runs/50577308648/job/156062522694) | Exit 1 in `Fields.lean`. `Grand`, `Strip` and `Balance` built after the witness corrections. |
| [`6063656e2a`](https://github.com/randogelist/attack-on-stokes/commit/6063656e2ae7b85596ff0e83df3f9a5b943e20cd) | [Request](https://github.com/randogelist/test/blob/3ebc9c1954b1f8a74c8968739b1024ad8d3f32f6/requests/dai-urh-infrastructure-6063656e2a-e03.json) | [Job](https://github.com/randogelist/test/actions/runs/50576538381/job/156060136437) | Exit 1 in `Grand.lean` and `Strip.lean`. `Artin` and `Literal` built. |

Both corrections preserve the hypotheses and conclusions. The 54 `#print axioms` commands cover 47 distinct names across seven modules. For the second revision the worker reported `RHAxioms.RHAX00_FAMILY_DATA` for `ObjectTest.of_lift`. Reports from the failed `Fields.lean` elaboration cannot establish a pass.

This map describes the submitted source and its hypotheses. The request names `+OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHInfrastructure.main:leanArts`. Use the matching worker receipt for verification. The earlier [URHProjectAttachment pass](https://github.com/randogelist/test/actions/runs/50575035181/job/156055459581) covers only its own revision.

The register's seven original R_IMAGE supplier contracts retain their status. The alternatives above change the hypotheses of particular implications. They do not prove all seven contracts.
