# WX-03 / WX-I03 · Which finite Hecke factors give a literal Dedekind product?

**Pre-Lean paper result. The selected supplier remains open.** A Hecke
character of order $m$ gives a product of length $m$ if the selected
family represents every power at its own conductor. The proof includes
ramified primes. For a proposed list of finite-order Hecke characters,
a finite group calculation decides whether *any* number field can work,
even with different base fields. A counterexample shows why the abstract
family data alone cannot imply H-03.

The [WX-03 task](URH_WX_TASKS/WX-03_Finite_Hecke_Product.txt) and
[WX-I03 in revision 4](https://github.com/randogelist/attack-on-stokes/blob/7a248894a0f8f9510a6cdbe0f7adc6efd41dff05/DAI/URH_CONDITIONAL_CLOSURE_B-TIER.txt#L4785-L4796)
require the [same product](https://github.com/randogelist/attack-on-stokes/blob/7a248894a0f8f9510a6cdbe0f7adc6efd41dff05/DAI/URH_CONDITIONAL_CLOSURE_B-TIER.txt#L4852-L4854).
The original source references in Sections 1–6 were inspected at `7a24889`.
The [PreLean guide](URH_WX03_PRELEAN_PREFIX.txt) distinguishes two targets.
The original [check module](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX03Check.lean)
uses `mixedProduct` in both routes under `MixedSupply`. Section 3 goes
beyond the source, which tests a specified field given its arithmetic
data. [Worker 1](https://github.com/randogelist/test/actions/runs/50552969899/job/155986055576) built the five modules at `94bebf100d` with exit code 0.

**Section 7 adds uncompiled source.** The [cyclotomic target](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX03RationalCheck.lean)
derives the product for complete Dirichlet levels. It separates the literal
product and pointwise cover applications of [revision 5](URH_CONDITIONAL_CLOSURE_B-TIER.txt).

## 1. What must be constructed

Let $H$ denote `TheEndOfRH.RHAxioms.selectedFamilies.finiteHecke`.
Write $S=\{s\in\mathbb C:0<\Re s<1\}$ and $h_L=H.\mathrm{value}(L)|_S$.
A [literal value](../The_end_of_rh/DedekindRH/LiteralCoverage.lean#L58-L75)
is the function of a [Dedekind continuation](../The_end_of_rh/DedekindRH/Statement.lean#L15-L21)
over some number field. It is holomorphic on $\Omega=\mathbb C\setminus\{1\}$
and agrees with the ideal-counting zeta series on $\Re s>1$.

An object $L$ admits a **one-factor product** if some literal $d$
satisfies $d.\mathrm{val}|_S=h_L$. In this case take $n=1$ and $f(0)=L$.
The remaining predicate
[`ResidualProducts H`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXTrivial.lean#L110-L146)
requires the following for **each** $L$ admitting no one-factor product.
Choose a literal $d$, a natural number $n$ and a list
$f:\mathrm{Fin}(n)\to H.\mathrm{Object}$ such that

$$
(\exists i,\ f(i)=L)\quad\land\quad
\left(\forall s\in S,\ d.\mathrm{val}(s)=\prod_{i=0}^{n-1}h_{f(i)}(s)\right).
$$

The theorem `literalProduct_iff_residual` identifies this predicate
with existence of an H-03 provider whose
`dedekindValue d = d.val` for **every** $d$. The [record](../The_end_of_rh/TheEndOfRH/Providers/Arithmetic.lean#L23-L36)
requires the product identity for its chosen reading and only a zero
implication from that reading to $d.\mathrm{val}$. Section 5 shows why
the distinction matters.

### Why the selected data do not suffice

[`selectedFamilies`](../The_end_of_rh/UniversalRH/AxiomaticContext.lean#L11-L17)
replaces just the Dedekind coordinate of `RHAX00_FAMILY_DATA`.
Its [finite Hecke coordinate](../The_end_of_rh/TheEndOfRH/Providers/Coverage.lean#L10-L19)
is a [`StripLFamily`](../The_end_of_rh/TheEndOfRH/Core/Family.lean#L41-L51).
Each object has a holomorphic value on $S$ that is nonzero somewhere in
$S$. There is no character label or closure law in those fields.

**Counterexample to deduction from RHAX00 alone.** In a test instance,
leave every other coordinate fixed and use one object with value
$\sin(\pi/s)$ on $S$, extended arbitrarily elsewhere. It is holomorphic
there and equals $-1$ at $2/3$. For any proposed H-03 record, containment
and the product identity force its reading at the **same** extension $d$
to vanish at $1/n$ for every integer $n\ge 2$. By `zero_readout`,
$d.\mathrm{val}(1/n)=0$. These points accumulate at $0\in\Omega$.
The identity theorem on the connected set $\Omega$ forces
$d.\mathrm{val}(2)=0$, whereas the defining series at 2 has positive
terms including 1. This rules out even the weaker record for this instance.

Conversely, [`trivialSector_product`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXTrivial.lean#L66-L102)
supplies an instance with a literal product. Neither test instance
identifies the fixed $H$. In particular the counterexample does not
disprove WX-03 for $H$.

## 2. A containing product from powers of one character

**Sufficient input, only for a residual $L$.** Find a number field $k$
and a continuous finite-order idèle class character $\chi$ of $k$ of
order $m$ with $h_L(s)=L_k(s,\chi)$ on $S$. Here $L_k$ denotes the continued
Euler product over all finite places of $k$ with the primitive local
factors and no archimedean factors. For each $0\le j<m$ require a
selected object $L_j$ satisfying

$$
h_{L_j}(s)=L_k(s,\chi^j)\qquad(s\in S).
$$

Each power uses **its own conductor**, including $L_k(s,1)=\zeta_k(s)$.
The trivial character gives a one-factor product, so $m>1$ in the residual case.
Set $L_1=L$ itself. Other indices may reuse an object when the strip
values agree. No values of selected objects outside $S$ are prescribed.
It suffices to match each pair on a sequence of distinct points
converging inside $S$, by the identity theorem on the connected strip.

By [global reciprocity and existence, Milne V §5](https://www.jmilne.org/math/CourseNotes/CFT.pdf#page=187),
the open subgroup $\ker\chi$ gives a cyclic extension $E/k$ with
$G=\mathrm{Gal}(E/k)$ of order $m$. Use the convention sending a
uniformizer to arithmetic Frobenius in an unramified quotient.
The powers of $\chi$ enumerate $\widehat G$ once.

### Local calculation, including ramification

Fix a finite prime $v$ of $k$, put $q=Nv$ and $T=q^{-s}$.
Let $I\subseteq D\subseteq G$ be inertia and decomposition groups.
Write $e=|I|$, $r=|D/I|$ and $g=[G:D]=m/(er)$.
For a character $\psi$ of $G$, the local factor is 1 if $\psi|_I\ne1$.
Otherwise it is $(1-\psi(\phi)T)^{-1}$, with $\phi$ a Frobenius lift.
This follows from local reciprocity since local units map onto inertia
and $\phi I$ generates $D/I$.

The surviving characters are the $m/e$ characters of $G/I$. Evaluating
them on the element $\phi I$ of order $r$ gives each $r$th root of
unity exactly $g$ times. Indeed, in a cyclic group of order $m/e$,
evaluation of a generator of its dual on that element has order $r$.
Hence

$$
\prod_{j=0}^{m-1} L_{k,v}(s,\chi^j)
=\prod_{\omega^r=1}(1-\omega T)^{-g}
=(1-T^r)^{-g}
=\prod_{w\mid v}(1-(Nw)^{-s})^{-1}.
$$

There are $g$ primes $w$ with $Nw=q^r$. In particular a totally ramified
prime contributes $(1-T)^{-1}$ from the trivial power. Deleting that
prime from every power would give 1 instead.

### From the right half-plane to the strip

Absolute convergence gives the complex identity
$\zeta_E(s)=\prod_{j=0}^{m-1}L_k(s,\chi^j)$ on $\Re s>1$.
By [Hecke continuation, Paulin §10.7](https://math.berkeley.edu/~apaulin/NumberTheoryNotes.pdf#page=95),
the finite parts are holomorphic on $\Omega$. For a finite-order
character the only norm twist that can occur is the trivial character.
In that case removing the gamma factors cancels the completed pole at 0.

Use the product of these continued functions on $\Omega$, with any
value at 1, as the continuation over $E$. The two preceding facts
supply both fields of the continuation proof. Its literal value $d_L$
therefore satisfies

$$
d_L.\mathrm{val}(s)=\prod_{j=0}^{m-1} h_{L_j}(s)\qquad(s\in S).
$$

This proves the residual clause for $L$. Only the strip equalities of
the selected factors were used. If the identifications hold on all of
$\Omega$ for every object, the same computation also gives the inputs
of [`productOfEuler`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXProduct.lean#L35-L49).

## 3. An exact test for a proposed list

The cyclic construction is sufficient. There is also a converse test
that permits different base fields and does not require the proposed
list to contain all powers. It uses more arithmetic input about the
objects being tested.

Fix a nonempty finite list $B$ of selected objects, allowing repeats.
For each occurrence $a$ suppose the following identification holds
on $S$, with $k_a,\chi_a$ as in Section 2 and $T_a$ a finite set of
unramified finite primes of $\chi_a$ at which a factor was removed.

$$
h_a(s)=L_{k_a}(s,\chi_a) R_a(s),\qquad
R_a(s)=\prod_{v\in T_a}\bigl(1-\chi_a(\mathrm{Frob}_v)(Nv)^{-s}\bigr).
$$

A prime at which the primitive factor is already 1 does not enter $T_a$.
Choose embeddings into one algebraic closure of $\mathbb Q$. Let $M$
be the normal closure over $\mathbb Q$ of the compositum of the cyclic
extensions $E_a/k_a$ from Section 2, using $E_a=k_a$ for $\chi_a=1$.
Define

$$
G=\mathrm{Gal}(M/\mathbb Q),\qquad
J_a=\mathrm{Gal}(M/k_a),\qquad
\Theta_a=\mathrm{Ind}_{J_a}^{G}\widetilde\chi_a,
$$

where $\widetilde\chi_a$ is inflated from $\mathrm{Gal}(E_a/k_a)$.

**List criterion.** The product of the $h_a$ on $S$ is a literal value
restricted to $S$ if and only if

1. every $T_a$ is empty, and
2. some subgroup $U\le G$ satisfies the character identity
   $\sum_{a\in B}\Theta_a(x)=\#\mathrm{Fix}_{G/U}(x)$ for every $x\in G$.

The right side counts fixed left cosets. It is the character of a
**transitive** permutation action. One can enumerate conjugacy classes
of subgroups and compare one value per conjugacy class of elements.
The candidate field is $M^U$. In particular $M$ is calculated from the
factors before any target field is known.

**Proof of sufficiency.** Artin inflation and induction identify the
Artin function of $\Theta_a$ over $\mathbb Q$ with that of $\chi_a$
over $k_a$ [by Klüners and Nicolae, Propositions 1–2](https://arxiv.org/pdf/1509.06883#page=2).
Reciprocity identifies the latter with the primitive Hecke function,
with the local convention of Section 2. The permutation character
$\mathrm{Ind}_U^G 1$ gives $\zeta_{M^U}$. Equal characters give isomorphic
complex representations, so at every prime the operators of Frobenius
on inertia invariants agree up to conjugacy. Their local reciprocal
determinants agree, including at the ramified primes. Direct sums
multiply these factors. With every $R_a=1$, the product gives the
required continuation as in Section 2.

**Proof of necessity.** Suppose a literal continuation over $K$ agrees
on $S$ with the product. All the displayed Hecke continuations and
corrections are holomorphic on $\Omega$. The identity theorem extends
the equality to $\Omega$, in particular to $\Re s>1$.

Take a finite Galois extension $N/\mathbb Q$ containing $M$ and the
normal closure of $K$. Write $\Gamma=\mathrm{Gal}(N/\mathbb Q)$ and
$V=\mathrm{Gal}(N/K)$. Exclude the finitely many rational primes
ramified in $N$ or lying below a prime in any $T_a$. At every remaining
prime $p$, comparison of the coefficient at $p$ gives

$$
\left(\mathrm{Inf}_{G}^{\Gamma}\sum_{a\in B}\Theta_a\right)(\mathrm{Frob}_p)
=\#\mathrm{Fix}_{\Gamma/V}(\mathrm{Frob}_p).
$$

Indeed the coefficient of $p^{-s}$ is the trace in the local reciprocal
determinant. Coefficients are unique by absolute convergence. A first
nonzero difference at $n$ would survive multiplication by $n^\sigma$
and passage to real $\sigma\to\infty$ by dominated convergence.
Chebotarev gives a prime outside the finite exceptions in every
conjugacy class, so the characters coincide on $\Gamma$.
This is the argument of [Klüners and Nicolae, Proposition 3](https://arxiv.org/pdf/1509.06883#page=2)
over the rational base, with finitely many primes omitted.

Every element of $\mathrm{Gal}(N/M)$ now fixes as many cosets as the
identity, hence fixes all of them. In particular it fixes $V$ and
belongs to $V$. Thus $K\subseteq M$, and the equality descends to
condition 2 with $U=\mathrm{Gal}(M/K)$.

By the same Artin identities the product **before** deletions equals
$\zeta_K$ on $\Re s>1$. Consequently $\prod_a R_a(s)=1$ there, first
on the real ray by positivity of $\zeta_K$, then everywhere by analytic
uniqueness. This is a finite product of entire functions. Each deleted
factor has a zero on $\Re s=0$ since its Frobenius value has modulus 1.
There is no pole to cancel that zero. Hence every $T_a$ is empty. This
proves necessity.

## 4. Consequences for selected factors with arithmetic labels

**One-factor products and multiplicities.** The multiplicity of the trivial
representation in a transitive permutation representation is 1.
By Frobenius reciprocity its multiplicity in $\Theta_a$ is 1 for
$\chi_a=1$ and 0 otherwise. Every successful list has exactly one
trivial character, counted with multiplicity. A labelled object admits a
one-factor product exactly when $\chi_a=1$ and $T_a=\varnothing$. The degree
check at the identity gives $\sum_a [k_a:\mathbb Q]=[G:U]$.

**Finite family.** Suppose the entire set of available objects is finite
and each has a label as in Section 3.
A deletion anywhere rules out a literal provider. Otherwise form $M$
using *all* labels. The proof in Section 3 works in this larger field
by inflation. For each required $L$ look for a subgroup $U\le G$ and
nonnegative integer multiplicities $c_a$ with

$$
c_L\ge 1,\qquad
\sum_a c_a\Theta_a=\mathrm{Ind}_U^G 1,\qquad
\sum_a c_a[k_a:\mathbb Q]=[G:U]\le |G|.
$$

The last equality bounds every multiplicity. A solution expands to a
list, and every literal witness gives a solution. This gives a finite
test for the whole family from the group and character tables with
subgroup data. The word “finite” in finite-order Hecke imposes no
such finiteness on $H.\mathrm{Object}$.

**Over $\mathbb Q$.** If all characters have base field $\mathbb Q$,
the field $M$ of any proposed list is abelian over $\mathbb Q$.
The permutation character of $G/U$ is the
sum of all characters trivial on $U$, each once. They form a subgroup
of $\widehat G$. Any successful list containing $\chi$ must therefore
contain every power of $\chi$ in primitive normalization. Conversely
Section 2 uses exactly those powers. Thus for this model the literal
provider exists exactly when there are no deletions and each represented
character has all its powers represented, including the trivial one.
When a list exists for order $m$, the shortest has length $m$. Equal labels on different
objects cause no problem since the prescribed object can occupy its
own slot.

**An example with two base fields.** Let $M$ be the splitting field of
$X^3-2$ over $\mathbb Q$. Eisenstein at 2 and the nonsquare discriminant $-108$
give $G=S_3$. Set $k=\mathbb Q(\sqrt{-3})=M^{A_3}$ and take a
nontrivial character $\chi$ of $\mathrm{Gal}(M/k)=A_3$. On the classes
of the identity, transpositions and 3-cycles, the induced character has
values $(2,0,-1)$, since on $A_3$ it is $\chi+\chi^{-1}$ and it
vanishes outside $A_3$. Adding $(1,1,1)$ gives $(3,1,0)$, the action
on the three roots. Therefore

$$
\zeta_{\mathbb Q(\sqrt[3]{2})}(s)=\zeta_{\mathbb Q}(s)L_k(s,\chi).
$$

A family representing just these two factors has a literal provider.
It lacks the trivial power over $k$. Indeed $\zeta_k$ has degree two,
whereas $\zeta_{\mathbb Q}$ has degree one, and $L_k(s,\chi)$ lacks
the trivial constituent of $\zeta_k$. Thus requiring all powers over
the original field would miss valid lists.

## 5. Zero coverage and the literal reading

Even without any selected companions, the arithmetic label of Section 3
gives a fixed field covering the object's zeros. Every correction factor
is nonzero on $S$ since $(Nv)^{-\Re s}<1$. Thus a zero of $h_L$ is a
zero of the primitive function. The cyclic calculation in Section 2
puts it in $\zeta_{E_L}$ at the same point using the *arithmetic*
powers. Those powers need not be available as selected objects.

For example, consider the family consisting only of the primitive
quadratic Dirichlet character modulo 4. Write $h$ for its continued
function and $d_0$ for the continuation of $\zeta_{\mathbb Q(i)}$.
At an odd prime $p$, Frobenius sends $i$ to $i^p$, so its sign is
the character modulo 4. At 2 the nontrivial character is ramified.
Section 2 for $\mathbb Q(i)/\mathbb Q$ gives
$d_0.\mathrm{val}(s)=\zeta_{\mathbb Q}(s)h(s)$ on $S$.
A length-one list with extension $d_0$ and reading $h$ at $d_0$, using
$d.\mathrm{val}$ at all other $d$, meets the record's zero implication
and product identity. But no list of this family's factors can give a
literal product, since it cannot contain a trivial character. This is
why the construction below keeps the literal reading everywhere.

## 6. Conditional assembly on the selected family

Use Section 1 for the one-factor cases. For each remaining $L$, assume
we have the data of Section 2 or a successful list from Section 3
containing the actual $L$. The method may vary with $L$.
Choose once for each $L$ a
tuple $(d_L,n_L,f_L,i_L)$ with its strip identity and $f_L(i_L)=L$.
Classical choice suffices. No choice depends on an evaluation point.

| Field of `FiniteHeckeDedekindProduct literalDedekindFamily H` | Value or proof |
|---|---|
| `extension L` | $d_L$ |
| `dedekindValue d` | $d.\mathrm{val}$ on all of $\mathbb C$, for every literal $d$ |
| `count L` | $n_L$ |
| `factor L` | $f_L$ indexed by $\mathrm{Fin}(n_L)$ |
| `contains L` | $i_L$ with $f_L(i_L)=L$ |
| `product_identity L s` | The chosen identity for every $s\in S$ |
| `zero_readout d s` | Pair $s\in S$ with $d.\mathrm{val}(s)=0$, also for $d$ outside the image of `extension` |

If $h_L(\rho)=0$ in $S$, the $i_L$ factor vanishes. The finite
product is zero, so $d_L.\mathrm{val}(\rho)=0$. This is precisely
[`finiteHecke_zero_cover`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHBXSplit.lean#L14-L26).
No line law or division by a complementary factor occurs.

The resulting record $P$ fills `h3` of
[`selected_b_tier_root`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHBTier.lean#L52-L62).
In the image route the same $P$ is
[`DownwardProviders.classField`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHCanonical.lean#L28-L31)
in the first argument of
[`selected_urh_of_images`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXImage.lean#L121-L134).
The other inputs to either result remain separate.

**What remains for $H$.** No individual selected label or one-factor case
can be read off from RHAX00. If Section 3 labels are supplied for every
object, the exact remaining checks are that there are no deleted factors
and that every nontrivial object occurs in a list passing the transitive
character test. The test is finite for a given list. Searching an
unspecified family for companions is a separate existence problem.
Without labels the exact residual predicate is the one in Section 1.
[`RHAX04_CLASS_FIELD_PRODUCT`](../The_end_of_rh/FiniteHeckeGRH/Axioms.lean#L11-L14)
already assumes the requested record and is unused here.

## 7. A complete Dirichlet level gives a literal product

Fix an integer $n\ge1$. Write $X_n$ for all complex Dirichlet characters
modulo $n$, $\chi^\ast$ for the primitive character inducing $\chi$ and
$K=\mathbb Q(\zeta_n)$. There is an explicit choice of field and list,
with repetitions allowed among the selected representatives. On $\Re s>1$,

$$
\zeta_K(s)=\prod_{\chi\in X_n}L(s,\chi^\ast).
$$

The [cyclotomic construction](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX03Cyclotomic.lean)
uses the right side to define a continuation off 1. The proof below also
covers $n=1$, powers of 2 and levels with noncyclic unit group.

### Characters at a rational prime

Fix $p$, put $m=n/p^{v_p(n)}$ and $T=p^{-s}$. A character contributes
a nontrivial local factor precisely when $p$ does not divide its conductor.
Its conductor then divides $m$. Raising the level from $m$ to $n$ is
injective and its image is exactly this set of characters. For a lift of
$\psi\in X_m$ the primitive value at $p$ is $\psi(p)$. All other factors
are 1. This is the reindexing in [`remove_p_part`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX03Characters.lean).

Let $r$ be the order of $p$ in $(\mathbb Z/m\mathbb Z)^\times$, with
$r=1$ for $m=1$. The image of $\psi\mapsto\psi(p)$ is a finite cyclic
subgroup of $\mathbb C^\times$. If it has order $b$, every $\psi$ takes
$p^b$ to 1. Character separation gives $p^b=1$ modulo $m$, hence $r\mid b$.
Conversely every image element has $r$th power 1, so $b\mid r$.
Each value occurs $g=\varphi(m)/r$ times by the kernel count. Thus

$$
\prod_{\chi\in X_n}(1-\chi^\ast(p)T)^{-1}
=\prod_{\psi\in X_m}(1-\psi(p)T)^{-1}
=(1-T^r)^{-g}.
$$

For example, at $n=24$ and $p=3$, four of the eight characters survive.
Their values are $1,1,-1,-1$. The product is $(1-T^2)^{-2}$.
At $n=p^k$ the sole survivor is the primitive trivial factor $(1-T)^{-1}$.

### Prime ideals give the same product

[`grouped_euler` and `splitting`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX03Splitting.lean)
start with [WX-02's prime-ideal Euler product](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXDedekindEuler.lean).
Every nonzero prime ideal lies above a unique rational prime, obtained
from the norm of its contraction to $\mathbb Z$. Regroup the convergent
product by this map. In a Galois field each ideal above $p$ has norm
$p^f$, where $f$ is the common residue degree. If there are $a$ such
ideals and the ramification index is $e$, then $aef=[K:\mathbb Q]$.

The [cyclotomic splitting formulas](../LeanCutout/NativeMathlib/MMSMFoundation/Mathlib/NumberTheory/NumberField/Cyclotomic/Ideal.lean)
give $f=r$ and $e=\varphi(p^{v_p(n)})$, including $e=1$ when $p\nmid n$.
Since $[K:\mathbb Q]=\varphi(n)=e\varphi(m)$, cancellation gives
$ar=\varphi(m)$ and $a=g$. This is precisely the factor above. Uniqueness
of the Euler product limit gives the identity throughout the half-plane.
The finite product is holomorphic away from 1. Each primitive character
of level $n$ occurs as itself after passing to individual conductors.
This supplies the mathematical data of [`CyclotomicFactorizationSupply`](../The_end_of_rh/TheEndOfRH/Providers/Arithmetic.lean#L51-L69).

### What this removes from WX-03

For [`LevelAt H L`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX03Rational.lean)
choose one level $n$ and a slot $\chi$ whose primitive function matches
$L$ on the strip. Find a selected match for every other slot. Each match
may use its own accumulation point. Put $L$ itself in the prescribed slot,
even when another object has identical values. The continuation just
constructed supplies the literal product. No Euler identity for the
selected functions outside the strip needs to be assumed.

The condition `OutsideLevels H` asks for literal lists only for objects
that have neither a singleton nor a complete level. This is equivalent
to existence of a product with the literal reading. A complete level is
sufficient and can be larger than the cyclic list in Section 2.

For [`RationalAt H L`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX03Cover.lean)
a single primitive character with finitely many deleted Euler factors
suffices. Each deleted polynomial is nonzero on the strip, so the
primitive character's cyclotomic field contains every strip zero of $L$.
No companion in $H$ is required for this implication. Section 37.2 of
revision 5 can use the resulting cover. This argument supplies no
literal identity for the imprimitive function.

The two cases are uncompiled PreLean. The actual selected labels and
the residual lists or zero inclusions must still be supplied.
