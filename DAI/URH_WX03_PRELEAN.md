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
The [PreLean guide](URH_WX03_PRELEAN_PREFIX.txt) distinguishes the check targets.
The original [check module](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX03Check.lean)
uses `mixedProduct` in both routes under `MixedSupply`. Section 3 goes
beyond the source, which tests a specified field given its arithmetic
data. [Worker 1](https://github.com/randogelist/test/actions/runs/50552969899/job/155986055576) built the five modules at `94bebf100d` with exit code 0.

**[Worker 1](URH_WX_NATIVE.md) checked the Section 7 source at `a776f38708`.** The [cyclotomic target](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX03RationalCheck.lean)
derives the product for complete Dirichlet levels. It separates the literal
product and pointwise cover applications of [revision 5](URH_CONDITIONAL_CLOSURE_B-TIER.txt).

**[Worker 1](URH_WX_NATIVE.md) checked the Lean modules for §§8–9 via `URHWXPreleanCheck` at `46b0812e33`.** The [conductor target](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX03ConductorCheck.lean)
asks for an individual Dirichlet presentation of each object. With this
input, test a literal full cyclotomic product at just the object's
conductor. The seven-field record alone needs no selected companions.
The distinction holds even for one nonprincipal character.

**Sections 10–12.** The [power target](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX03PowerCheck.lean)
allows every cyclotomic subfield. A quadratic character modulo 5 needs
two slots where a full level would need four. Section 12 gives a second
paper proof of necessity over $\mathbb Q$ using the simple pole.

**Sections 13–14.** The [classification target](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX03ClassificationCheck.lean)
uses only the first trace at each prime to treat arbitrary target
fields for Dirichlet lists. It recovers the field up to isomorphism,
gives a finite test for a proposed list and makes the power test
necessary for *every* literal provider under a Dirichlet model.
[Worker 2](URH_WX_NATIVE.md) checked both targets via `URHWXExtensionCheck` at `32785d4522`.

**Sections 15–18.** [Worker 2](URH_WX_NATIVE.md) checked these 14 modules at `9f8d633527`. The [block target](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX03BlockCheck.lean)
allows one selected object to represent several Dirichlet factors.
A finite search gives all possible list lengths from the available
character sets at a common level. The least length also stabilizes
along factorial levels for each object with a successful list.
Under a block model the same criterion characterizes `MixedSupply`
in the [joint URH applications](URH_JOINT_CLOSURE.md).

**Sections 19–23.** The uncompiled [split-prime target](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX03SplitCheck.lean)
allows Euler products over different base fields. A constant first
coefficient at almost all completely split primes confines **every**
literal target to a subfield of a finite Galois extension. A finite
search with repeated factors then recovers all attainable lengths,
given the relevant coefficient rows and a spanning set of columns.
Section 23 identifies precisely when the same list also admits the
stronger trace comparison.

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

The actual selected labels and the residual lists or zero inclusions
must still be supplied. See [the source ledger](URH_WX_NATIVE.md) for
the scope of individual checks.

## 8. Which lists give the full cyclotomic zeta function?

Fix a [Dirichlet presentation](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX03Labels.lean)
$a=(q,\chi)$ with $q>0$. Write $d$ for its conductor and
$a^\ast=(d,\chi^\ast)$ for the primitive pair. The condition `a.Full`
means $\chi^\ast(p)=0$ at every prime divisor $p$ of $q$. Equivalently
$q$ and $d$ have the same prime divisors. For example, lifting the
nonprincipal character modulo 3 to 9 leaves its L-function unchanged.
Lifting it to 6 removes the Euler factor at 2.

### A specified list

Take a finite list $a_i=(q_i,\chi_i)$, in any order and allowing
repetitions. For $n>0$ the identity

$$
\prod_i L(s,\chi_i)=\zeta_{\mathbb Q(\zeta_n)}(s)\qquad(s\in S)
$$

holds for the continuation of Section 7 exactly when both tests pass.

1. The primitive pairs $a_i^\ast$ are a permutation of the primitive
   pairs of all characters modulo $n$. In particular the length is $\varphi(n)$.
2. Every $a_i$ satisfies `Full` at its presented modulus $q_i$.

The [source criterion](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX03Recognition.lean)
is `Cyclotomic.product_iff`. These are finite character-table checks for
specified moduli and exact characters. They give a mathematical test,
without requiring a decision procedure for arbitrary complex inputs.

**Recovering the permutation.** Both sides continue off 1, so equality
on $S$ implies equality on $\Re s>1$. Use the [normalized logarithmic series](../LeanCutout/NativeMathlib/MMSMFoundation/Mathlib/NumberTheory/EulerProduct/DirichletLSeries.lean)
with coefficients $\chi(r)\Lambda(r)/\log r$ for $r>1$ and zero at 1.
They have modulus at most one. Exponentiating gives the L-function.
The series tend to zero along the positive real axis. The logarithm is
therefore unique sufficiently far to the right, and `EulerLog.coeff_eq`
identifies every positive-index coefficient. At a prime $p$ this gives
equality of the sums of the two lists of characters evaluated at $p$.

Lift every character on both sides to a common multiple $M$ of their
moduli. For every unit $x$ modulo $M$, choose [a prime representing it](../LeanCutout/NativeMathlib/MMSMFoundation/Mathlib/NumberTheory/LSeries/PrimesInAP.lean).
Lifting preserves all values there. At a nonunit every lifted character
is zero. Thus both sums agree at **all** residues. At 1 we recover the
length. Multiplying by the inverse of any one target character and
summing over all residues gives $\varphi(M)$ on the target side.
Indeed, different characters of level $n$ have different primitive pairs
and lifts. On the proposed side the sum would vanish if that character
were absent. Each target slot therefore has a preimage, and the lengths
agree. Equal lifts have identical conductors and primitive characters.
This proves [the permutation assertion](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX03Permutation.lean).

**Testing the missing factors.** Write

$$
R_i(s)=\prod_{p\mid q_i}(1-\chi_i^\ast(p)p^{-s}).
$$

The permutation identifies the product of the primitive functions.
Cancel it near 2, where it is nonzero, to get $\prod_i R_i=1$ there.
Analytic uniqueness gives this identity throughout $\mathbb C$ because
all the corrections are entire. If $\chi_i^\ast(p)\ne0$, its factor
vanishes at $\log(\chi_i^\ast(p))/\log p$. Thus each correction is
identically one factor by factor. The reverse implication follows
by reindexing Section 7.

### A prescribed object and an unknown level

A [`DirichletModel H`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX03Conductor.lean)
specifies one label $a_L$ per actual object and a strip match with its
L-function. It imposes no closure on the family. For $d$ the conductor
of $a_L$, the test `M.Ready L` has two clauses.

* $a_L$ is full.
* For each $\psi$ modulo $d$, some selected object has a full label with
  primitive pair $(\mathrm{cond}(\psi),\psi^\ast)$.

If **any** containing list gives the full cyclotomic product of level
$n$, the designated slot in the permutation shows $d\mid n$. Lift each
$\psi$ from $d$ to $n$ and use its slot. This gives both clauses.
Conversely, put $L$ itself in the slot of its primitive character
modulo $d$, then use the other matches. This gives a product at $d$.
Consequently $d$ is the least successful full level under divisibility.
There are just $\varphi(d)$ slots to consider. Finding the selected
objects for them can still require a search in an infinite family.

This proves `DirichletModel.level_iff` and `minimal`. The remaining
literal obligation `M.OtherFields` asks only about objects with no
singleton and a failed conductor test. Their witness must differ
on the strip from **every** full cyclotomic zeta function. A proper
subfield can still work. For instance, the quadratic character modulo
5 and the primitive trivial character can give the quadratic subfield
by Section 2, although the full level 5 requires four slots. Section 4
uses class field theory for the broader paper criterion. The conductor
source handles full cyclotomic targets without that classification.

## 9. Individual labels suffice for the project record

This is the Dirichlet case of [BX-18, Section 37.1](URH_CONDITIONAL_CLOSURE_B-TIER.txt).
The [construction](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX03Record.lean)
uses no countability assumption on $H.\mathrm{Object}$. Count the possible
labels instead, since each modulus has finitely many characters.

Enumerate the labels, retaining one index per label. At each step with
conductor $d$, choose a level $N=dp$ with $p$ a prime greater than the
previous degree plus one. Then $p-1=\varphi(p)\mid\varphi(N)$, so the
degrees strictly increase. Two assigned continuations cannot agree
even on the strip. Applying the length argument of Section 8 to the
two canonical products would force equality of their degrees. Thus
the assignment never uses the unspecified value at the pole to tell
fields apart.

A strip zero of the label is a zero of its primitive function because
the correction factors are nonzero there. Its primitive character lifts
from $d$ to $N$, so Section 7 puts that same zero in the assigned literal
continuation. This argument uses the arithmetic factors at level $N$.

For each selected $L$, take that assigned extension and the single
selected factor $L$. At a used extension on $S$, the reading is the
assigned label's L-function. Injectivity makes this well defined even
when many objects have the same label. The strip match proves the
one-term identity. The zero implication follows from the preceding
paragraph. At unused extensions and off $S$ use the literal value.
These choices supply the seven fields of `selected_record M`.

**Why keep two constructors?** Every literal list of Dirichlet functions
for **any** number field has a principal character slot. Otherwise its
product extends holomorphically across 1. Continuing the equality to
the right and multiplying by $s-1$ would give a zero Dedekind residue.
For the family consisting of one nonprincipal character modulo 3, the
record exists while a literal product is impossible. The [scope example](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX03Principal.lean)
proves this separation at the level of the proposed source.

The [selected applications](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX03ConductorCheck.lean)
use the original readout root and the shared Grand image with signed
orders in revision 6. `selected_literal M h` keeps the literal reading
everywhere and needs `h : M.OtherFields`. `selected_record M` uses the
auxiliary reading just described. Both require the actual `M`. No such
model follows from the bare selected family data, and general finite
Hecke characters need not be Dirichlet characters over $\mathbb Q$.

## 10. Euler products for all cyclotomic subfields

Let $n>0$, $B=\mathbb Q(\zeta_n)$ and $G=\mathrm{Gal}(B/\mathbb Q)$.
Choose any subgroup $X$ of the complex Dirichlet characters of level
$n$. Via the cyclotomic exponent, put $H_0=\bigcap_{\chi\in X}\ker\chi$
in $G$ and $F=B^{H_0}$. Write $A^\perp$ for the characters trivial on
$A\le G$. The duality in Mathlib's
`IsCyclotomicExtension.Rat.intermediateFieldEquivSubgroupChar` gives
$X=H_0^\perp$ and $|X|=[F:\mathbb Q]$. We claim

$$
\zeta_F(s)=\prod_{\chi\in X} L(s,\chi^\ast),\qquad \Re s>1.
$$

The right side therefore supplies a continuation on $\Omega$. This
works for noncyclic $X$ and for the trivial subgroup.

### The two groups above a rational prime

Fix $p$, a prime $P$ of $B$ above $p$, inertia $I$ and decomposition
group $D$ at $P$. Set $m=n/p^{v_p(n)}$ and write
$\pi:G\to(\mathbb Z/m\mathbb Z)^\times$ for reduction of the exponent.
This map is onto. In the case $m=1$ the target group is trivial. Then

$$
I=\ker\pi,\qquad D=\pi^{-1}(\langle p\bmod m\rangle).
$$

Indeed, $\zeta_n^{p^{v_p(n)}}$ still has order $m$ modulo $P$, since
$p\nmid m$. Inertia fixes its reduction, and every element of $D$
acts on the residue field by a power of Frobenius. These give the
two inclusions from left to right. For equality let $f_B,g_B$ be
the residue degree and prime count at $p$ in $B$. The left indices
are $f_Bg_B,g_B$. Those on the right are $\varphi(m)$ and
$\varphi(m)/\mathrm{ord}_m(p)$. Section 7 identifies both pairs.
This [calculation](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX03Frobenius.lean)
avoids choosing a Frobenius element on the ramified part.

### Multiplicities in the smaller field

A character survives at $p$ exactly when it factors through $m$,
equivalently when it belongs to $I^\perp$. Indeed $p\nmid
\mathrm{cond}(\chi)$ is equivalent to $\mathrm{cond}(\chi)\mid m$.
Choose any $\sigma$ mapping to $p\bmod m$. For a survivor,
$\chi(\sigma)=\chi^\ast(p)$ by evaluation at the reduced level.
Among these characters, $\chi(\sigma)=1$ precisely when $\chi$ is
trivial on $D$. See the [annihilator argument](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX03Annihilator.lean).

For $F$, write $e,f,g$ for ramification index, residue degree and
prime count. The surviving group is $(H_0I)^\perp$ and the kernel
of evaluation is $(H_0D)^\perp$. Their cardinalities are

$$
[G:H_0I]=fg,\qquad [G:H_0D]=g.
$$

To see this, $I\cap H_0$ and $D\cap H_0$ have orders $e'$ and
$e'f'$ for $B/F$. Dividing $|I|$ and $|D|$ by these orders gives
$e$ and $ef$ by multiplicativity in the tower. Divide
$[G:H_0]=efg$ by the two ratios. The [tower proof](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX03Tower.lean)
uses no choice of generators.

The image of evaluation has order $f$ in $\mathbb C^\times$, hence
consists of all $f$th roots of unity. Each occurs $g$ times. Putting
$T=p^{-s}$ gives the [local identity](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX03SubfieldLocal.lean)

$$
\prod_{\chi\in X}(1-\chi^\ast(p)T)^{-1}=(1-T^f)^{-g}.
$$

All nonsurvivors contributed 1. Taking the two convergent Euler
products gives [`Abelian.factorization`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX03Subfield.lean).
The identity theorem gives the same strip function for any continuation
of this field. The construction imposes no value restriction at 1.

## 11. The shortest list for the designated character

For **any** strip family, [`PowerAt H L`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX03Powers.lean)
asks for a character $\chi$ matching $L$ after passage to its primitive
part, and one selected match for each other distinct member of
$\langle\chi\rangle$. Put $L$ itself in the generator slot. Enumerate
the subgroup once, independently of $s$. Section 10 gives a literal
list of length $\mathrm{ord}(\chi)$. Interior accumulation matches
suffice as in Section 2. Thus `OutsidePowers H` requires literal lists
only for objects having neither a singleton nor such power matches.
`literal_iff_powers` gives the exact equivalence with a provider using
the literal reading everywhere.

Suppose now that `M : DirichletModel H` is given. For a fixed $X$,
[`Abelian.product_iff`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX03SubfieldTest.lean)
tests a proposed list of length $k$. Its original labels must all be
full as defined in Section 8, and there must be a bijection from $X$
to the slots identifying their primitive pairs. The permutation and
correction arguments of Section 8 apply because distinct members of
$X$ have distinct primitive pairs.

Let $\theta$ be the primitive character of the designated object $L$,
of conductor $d$ and order $a$. The test `M.PowerReady L` asks for

* a full label on $L$ itself, and
* a full selected label for the primitive pair of each
  $\psi\in\langle\theta\rangle$ at level $d$.

Any successful list for any $X$ at any $n$ forces $d\mid n$.
The lift of $\theta$ belongs to $X$, since the designated slot has
that primitive pair. Lifting is an injective homomorphism, so $a$
divides $|X|=k$ and all powers lift into $X$. Their slots give the
required labels. Conversely the two clauses give a successful list
at $d$ of length $a$ by the preceding construction. In particular
$a$ is the **minimum length over all subgroup targets**.
[`shortestProduct`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX03Shortest.lean)
fixes the cyclic field and count explicitly. Only the list is chosen.

**A strict improvement.** Choose $\tau$ modulo 5 with $\tau(-1)\ne1$.
Then $\chi=\tau^2$ satisfies $\chi(2)=\tau(-1)\ne1$. It is primitive
and has order two since the character group has order four. Use as the
entire family the primitive normalizations of $X=\{1,\chi\}$. The
principal member is at conductor one. The other member has no singleton
by the residue argument of Section 9. A complete level would force all
four characters at conductor 5 by Section 8, which is impossible here.
The two members together give the quadratic subfield product. This
[example](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX03Quadratic.lean)
excludes even complete-level lists with repetitions at larger moduli.

## 12. Ruling out an unrelated field over the rational base

Here is a second proof of the rational necessity in Section 4. It uses
the simple pole and splitting of primes. The input is equality of a
finite product of Dirichlet L-functions, at their **given** moduli,
with a literal continuation for an arbitrary number field $K$ on $S$.
Let $n$ be the product of those moduli, $B=\mathbb Q(\zeta_n)$ and
$N$ the compositum of $B$ and the normal closure of $K$. Work in one
algebraic closure.

**From the list to splitting, on paper.** Continue the equality to
$\Re s>1$. Uniqueness of absolutely convergent Dirichlet series, as
in Section 3, gives equality of the coefficients at every $p^j$.
These are exactly the Taylor coefficients of the single local factor
in $T=p^{-s}$ because every other prime contributes its constant term.
Outside a finite set omit the primes dividing $n$, those ramifying
in $N$, and the discriminant primes of an integral primitive element
of $K$. If $p$ splits completely in $B$, then $p\equiv1\bmod n$.
All the character values at $p$ are 1. Inverting the two local
series with constant term 1 gives the polynomial identity

$$
\prod_{v\mid p\text{ in }K}(1-T^{f_v})=(1-T)^k.
$$

Every $f_v$ equals 1, since any larger degree supplies a root other
than 1. At a prime of $N$ over $p$, all conjugates of the chosen
primitive element therefore reduce into $\mathbb F_p$. They are
pairwise distinct modulo that prime by the discriminant exclusion.
The decomposition group can only permute these conjugates, and it
fixes each reduction. Hence it fixes each conjugate. It also fixes
$B$ since $p$ splits there. Thus it fixes $N$, and $p$ splits
completely in $N$.

**From splitting to degree, in the [pole argument](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX03Pole.lean).**
If $[N:B]\ge2$, at every nonexceptional prime of residue degree one
in $B$, the field $N$ has at least twice as many degree-one primes.
This bounds the square of the local factor of $B$ by that of $N$ for
real $r>1$. At every prime of higher residue degree in $B$, the square
is at most $(1-p^{-2})^{-2[B:\mathbb Q]}$. Each exceptional prime
costs at most $2^{2[B:\mathbb Q]}$ since $p^{-r}\le1/2$. Consequently
for $b=[B:\mathbb Q]$ and $u$ exceptional primes,

$$
|\zeta_B(r)|^2 \le 2^{2bu}\,|\zeta(2)|^{2b}\,|\zeta_N(r)|.
$$

Multiply by $(r-1)^2$ and let $r$ decrease to 1. The left side tends
to the positive square of the residue and the right side to zero.
This contradiction gives $[N:B]=1$. Therefore $K$ embeds in $B$.
Transporting ideals along this identification preserves their norms.
Section 10 now applies to $K$ and Section 11 forces the power test,
including the absence of genuine deletions at the original moduli.

The [power target](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX03PowerCheck.lean)
stops at `Pole.descent` and retains `M.BeyondSubfields`. The next
argument supplies the splitting implication using fewer coefficients.

## 13. Recovering a field from the first prime traces

Take a list $A$ of length $k$ with Dirichlet labels $(q_i,\chi_i)$.
Choose **any** positive $n$ divisible by all the given moduli, and
put $B=\mathbb Q(\zeta_n)$. Let $K$ be any number field with a
Dedekind continuation equal to the product on the strip. Its
normality and degree are unknown.

**Counting norm-$p$ ideals.** The identity theorem on
$\mathbb C\setminus\{1\}$ gives equality on $\Re s>1$.
Use [the WX-01 place logarithm](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXHeckePlaceSeries.lean)
with every local parameter set to 1. Its coefficient at a rational
prime counts precisely the places of norm $p$. Uniqueness of the
normalized logarithms in [`prime_trace`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX03PrimeTrace.lean)
therefore gives

$$
c_K(p)=\#\{v\mid p:Nv=p\}=\sum_i\chi_i(p).
$$

For $p\nmid n$ of residue degree one in $B$, the residue class of
$p$ modulo $n$ has order one. Each summand is 1, so $c_K(p)=k$.
For every rational prime,

$$
c_K(p)\le \#\{v\mid p\}\le\sum_{v\mid p}e_v f_v=[K:\mathbb Q].
$$

Each $e_v f_v$ is positive. Equality of the endpoints is equivalent
to $e_v=f_v=1$ for every $v$. This [splitting test](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX03FullSplit.lean)
also detects ramification.

**First determine $k$.** Embed $K$ and $B$ in a common finite Galois
extension $T/\mathbb Q$, for example the compositum of their normal
closures. Write $F$ for the image of $K$. Exclude primes at most
$\max(n,|\operatorname{disc}T|)$. Some remaining prime has residue
degree one in $T$. Otherwise the hypothesis of `Pole.obstruction` for
the pair $(T,T)$ would hold vacuously, contradicting the simple pole.
This prime is unramified, so it splits completely in $T$ and hence
also in $F$ and $B$. The count gives $k=[F:\mathbb Q]$. It follows
that **every** remaining prime of degree one in $B$ splits in $F$.

**Pass to a normal extension.** For a prime $P$ of $T$ over $p$, let
$D_P$ be its stabilizer, $H_F=\operatorname{Gal}(T/F)$ and
$v=P\cap\mathcal O_F$. The [relative index calculation](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX03Stabilizer.lean)
uses the orders of the two stabilizers in $T/\mathbb Q$ and $T/F$
and multiplicativity in the tower to obtain

$$
[D_P:D_P\cap H_F]=e(v/p)f(v/p).
$$

Thus splitting in $F$ means $D_P\le H_F$ for **every** $P$ over
$p$. The quantifier matters when $H_F$ is not normal. For simultaneous
splitting in $F$ and $B$, each conjugate of $D_P$ stabilizes a prime
above the same $p$ and lies in $H_F\cap H_B$. Each $D_P$ therefore
lies in the largest normal subgroup contained in that intersection.
Its [fixed field](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX03NormalCore.lean)
$E$ contains $F$ and $B$, is Galois over $\mathbb Q$, and has complete
splitting at those primes. Apply `Pole.descent` to $E/B$. This gives
$[E:B]=1$, hence $F\subseteq B$.

**Return to the given continuation.** A rational field isomorphism
induces a bijection of integral ideals, preserving every norm by the
induced isomorphism of quotient rings. The [transport argument](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX03Transport.lean)
identifies the ideal-counting series coefficient by coefficient.
The [embedding and image product](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX03Capture.lean)
thus keep the original continuation and apply Section 10 to the
image of $K$. No equality at the pole is needed.

## 14. A finite list test and the shortest literal provider

Lift each $\chi_i$ to level $n$ and call the result $b_i$. The
[table test](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX03Table.lean)
for equality on the strip with **some** literal Dedekind value is

1. $k>0$.
2. Each original label is full in the sense of Section 8.
3. The lifted characters $b_i$ are pairwise distinct.
4. For every $i,j$ there is an $\ell$ with $b_\ell=b_i b_j^{-1}$.

Necessity follows from Section 13 and the subgroup test of Section 11.
Conversely a nonempty set closed under quotients is a subgroup $X$.
Injectivity lists $X$ exactly once. Each lift has the same primitive
pair as its original label. Fullness makes the primitive product
agree with the original product on the strip. Section 10 constructs
its field. The criterion is independent of the chosen common level.
Fullness must be tested **before** lifting, since extra primes in $n$
could introduce new deletions in the lifted L-functions.

The [field recovery argument](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX03Unique.lean)
also gives uniqueness. For every embedding of a successful target
into $B$ the annihilator of its fixing subgroup is exactly the range
of $i\mapsto b_i$. Duality recovers the fixing subgroup, and the Galois
correspondence recovers the image field. Any two successful fields
are isomorphic over $\mathbb Q$. In particular the target is abelian
and its degree is $k$. This statement concerns products of Dirichlet
labels and makes no uniqueness assertion for general Dedekind zeta
functions.

Now fix an individual Dirichlet model `M` of $H$. For a selected
object $L$, let $a$ be the order of its primitive character. In the
[classification proof](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX03Classification.lean)
`M.length_iff L` keeps the proposed length and the occurrence of $L$.
Every successful list forces `M.PowerReady L`, and $a$ divides its
length. When that test passes, `M.least L` attains the minimum $a$
over all literal targets. Consequently the following are equivalent.

* There is a provider whose reading is $d.\mathrm{val}$ for every $d$.
* Every $L$ occurs in a list passing the four tests above.
* Every $L$ satisfies `M.PowerReady L`.

In particular `M.beyond_iff_ready` removes the apparent extra option
in `M.BeyondSubfields`. The [selected applications](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX03ClassificationCheck.lean)
use `selected_tables M h` in the original root and the shared order
root. The provider chooses the shortest cyclic lists even if the
input tables are larger. The finite test concerns a **given list**.
It supplies no search procedure through an arbitrary selected family.
The auxiliary reading of BX-18 remains separate. For WX-03 and WX-I03
the selected model and the required companions are still open, as is
the general construction for objects without these presentations.

## 15. When one selected object represents several characters

Suppose each selected $L$ agrees on the strip with

$$
h_L(s)=\prod_{j=1}^{r_L} L(s,\chi_{L,j}),\qquad r_L>0,
$$

at given positive moduli $q_{L,j}$. The [block model](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX03Blocks.lean)
accepts a separate interior accumulation point of matches for each
object. The width $r_L$ is determined by the strip function. Indeed,
the length comparison of Section 8 applies to any two presentations.
Thus an individual Dirichlet model exists precisely when every width
is one. This hypothesis on products of Dirichlet functions still needs
an arithmetic identification for the actual family.

**The two counts.** A list $f$ of $k$ selected objects has individual
positions $(i,j)$ with $1\le i\le k$ and $1\le j\le r_{f(i)}$.
Applying Section 14 to this combined list gives the exact test for
that proposed product. For any successful target field $K$,

$$
[K:\mathbb Q]=\sum_{i=1}^{k} r_{f(i)}.
$$

The provider's `count` is $k$. The selected object occupies its
entire slot. Choosing individual characters from inside a companion
would require another object with its own match.

### Finding every length at a common level

Fix a positive level $n$ divisible by all the given moduli under
consideration. Write $G$ for the group of complex Dirichlet characters
modulo $n$. Lift the labels of each $L$ to $G$ and let $B_L$ be the
set of their lifts. Call $L$ good if every original label is full
and the lifts within $L$ are distinct. Form the finite catalogue
$D=\{B_L:L\text{ is good}\}$, counting equal subsets once.

For a prescribed $L$, return the empty set of lengths if $L$ fails
its own test. Otherwise [search the subsets](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX03ExactCover.lean)
$C\subseteq D$ containing $B_L$. Keep $|C|$ exactly when

* the members of $C$ are nonempty and pairwise disjoint, and
* their union is closed under $x,y\mapsto xy^{-1}$.

The union is nonempty and hence is a subgroup. For necessity, a
successful combined list has distinct lifts. This gives injectivity
inside each block, disjoint supports at different positions and, since
all widths are positive, distinct supports for those positions.
The [indexed proof](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX03Grouped.lean)
establishes the converse as well. In [reconstruction](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX03BlockTest.lean)
choose $L$ itself for $B_L$ and one good representative for every
other member. Section 14 then gives a literal target, including all
ramified factors. A second object with the same support cannot repair
a deletion in $L$.

The resulting `M.spectrum hn L` comprises exactly the attainable
values of $k$. It is independent of the model and common level, with
$k\le [K:\mathbb Q]\le\varphi(n)$ for every successful list. When
all objects succeed, [`M.shortest`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX03BlockProduct.lean)
uses the least count for each one and keeps the literal reading for
every $d$. For a [finite carrier](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX03BlockFinite.lean)
take the least common multiple of the original moduli and enumerate
the good supports directly. For an infinite carrier the catalogue
at a fixed level is still finite. Identifying its members may require
additional information. The search examines $2^{|D|}$ subcollections.

**Example modulo five.** Arrange the four characters in two rows of
two, using the primitive factor of each character. Use the two row
products as the entire selected family. The product of both rows is
the cyclotomic zeta function. The row missing the identity cannot be
a singleton because a nonempty subgroup contains the identity. More
than two rows would exceed the degree bound of four. Its set of
lengths is therefore $\{2\}$. Both objects have width two, so this
[family](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX03BlockExample.lean)
has a literal provider and admits no individual Dirichlet model.

## 16. Unbounded moduli

For each positive $n$, keep only the objects all of whose original
moduli divide $n$. Write $S_n(L)$ for the spectrum from Section 15
in this subfamily, using the empty set when $L$ is absent. If $n\mid m$
then $S_n(L)\subseteq S_m(L)$, since the same objects still give the
same product. Every proposed list uses only finitely many moduli.
Consequently [the level argument](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX03BlockLevels.lean)
gives

$$
\operatorname{AtLength}(H,L,k)
\iff \exists n>0,\ k\in S_n(L)
\iff \exists b,\ \forall t\ge b,\ k\in S_{t!}(L).
$$

In the forward direction, take a common multiple $n$ for that list
and use $n\mid t!$ for $t\ge n$. In the reverse direction, one
occurrence suffices. Apply the result to a shortest list. Once it
appears, no later level can produce a smaller count. This gives
eventual equality of the minima without a prescribed stabilization
time. A first successful level need not exhibit a global minimum.

**A later stage shortens a list.** Here is a paper example. Let
$\theta$ be the quartic character modulo 5 with $\theta(2)=i$, and
let $\lambda$ be the quadratic character modulo 7 with $\lambda(3)=-1$.
The powers of 2 cycle through the four units modulo 5, and the powers
of 3 cycle through the six units modulo 7. At level 35 the two
coordinates are independent by the Chinese remainder theorem, so
$X=\langle\theta,\lambda\rangle$ has order eight. Use the primitive
factor of each character. Offer exactly five selected objects.

* Four individual factors correspond to $1,\theta,\theta^2,\theta^3$.
* The fifth is the product over $X\setminus\{1,\theta\}$, of width six.

For the prescribed $\theta$, the only possible list at levels $5!$
and $6!$ consists of all four singletons. Any subgroup containing
$\theta$ must contain its four powers. The fifth object appears at
$7!$. If used with $\theta$, it forces the missing identity and
leaves no room for any other singleton. These three objects cover
all of $X$. The spectrum is now $\{3,4\}$ and remains so at every
later stage. Thus the least selected count need not divide every
other count once a single object can supply several characters.
The two field degrees are eight and four, respectively.

With the model fixed, a literal provider exists precisely when each
object has a nonempty spectrum at **some** factorial level. The level
may depend on the object. This is `M.Stages`. The argument supplies
no finite rejection bound for unbounded levels.

## 17. The seven-field record from cyclotomic zero covers

For the auxiliary reading of BX-18, assume only countably many
distinct restrictions $h_L$ and one cyclotomic field per $L$ whose
continued zeta function contains all the zeros of $h_L$ on the strip.
The field must be fixed before the zero is specified.

Choose a representative per restriction and a covering level $m$
for it. [Passing to a multiple](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX03ZeroLevels.lean)
preserves every such zero, since every primitive pair at $m$ still
appears at the larger level. Enumerate the restrictions and give
successive ones multiples of strictly increasing totient. Multiplying
$m$ by a prime $p$ larger than the preceding degree plus one works
since $p-1$ divides $\varphi(mp)$. By Section 8, equality of the
resulting cyclotomic products on the strip would force equal degrees.

Assign one selected factor $L$ to the corresponding continuation.
Use $h_L$ as its reading on the strip and $d.\mathrm{val}$ elsewhere,
including on every unassigned continuation. Equality of assigned
fields forces equality of the two restrictions, so this is well-defined.
The fixed zero inclusions give `zero_readout`. Conversely any such
record with these cyclotomic extensions gives the required inclusions
by containment. [`ZeroAssignment.record_iff`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX03CyclotomicRecord.lean)
is restricted to that choice of extensions.

The [block construction](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX03BlockRecord.lean)
provides both hypotheses. Finite lists over the countable label type
form a countable type. A zero of a block forces one factor to vanish.
The deleted Euler factors have no strip zeros, so the corresponding
primitive factor vanishes in the cyclotomic product at a common
multiple of that block's moduli. Repeated characters and deletions
are permitted here.

**Selected scope.** The [selected applications](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX03BlockCheck.lean)
use `selected_block_record M` for this auxiliary reading and
`selected_blocks M h` for the everywhere literal reading. The latter
also accepts `M.Stages` or completeness at a common level. Both root
applications keep the remaining suppliers explicit. No block
identification for the actual selected family follows from the
abstract strip data. WX-03 and WX-I03 remain open.

## 18. Recovering the trace input of the joint argument

Fix a block model $M$ for $H$. For each $L$, a passing
[trace comparison](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX03Trace.lean)
gives a literal list containing $L$. We now go back from any literal
list to a trace comparison on the same objects and the same field.

**One coefficient map for all blocks.** Choose a common level $n$
for the list. Put $U=(\mathbb Z/n\mathbb Z)^\times$. For each
character $\chi$ of $U$, let $b_\chi$ be the normalized logarithmic
coefficient sequence of its primitive factor $\chi^\ast$. In particular,
$b_\chi(p^a)=\chi^\ast(p)^a/a$ for $a\ge 1$. For any $F:U\to\mathbb C$
set

$$
C(F)(m)=\frac{1}{\varphi(n)}
  \sum_{u\in U} F(u)\sum_{\chi\in\widehat U}\chi^{-1}(u)b_\chi(m).
$$

The [source](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX03ClassCoefficients.lean)
extends $F$ by zero and sums over all residues. Orthogonality in
$u$ gives $C(\psi)=b_\psi$ for each character $\psi$. This identity
holds even at primes dividing $n$. For example, the principal
character at level five contributes $1$ at $5$ through its primitive
factor of conductor one. Replacing it by the level-five character
in the logarithmic coefficients would give zero.

For $p\nmid n$ we also have $b_\chi(p)=\chi(p)$. Orthogonality in
$\chi$ then gives $C(F)(p)=F(p\bmod n)$ for **every** $F$. Dirichlet's
theorem gives a prime representing each unit class. This verifies the
common prime evaluation required by `TraceList.good_prime`.

**The field comparison.** Let $r_i$ be the sum of the lifted
characters of block $i$ and $v_i$ its original product. Section 15
forces every original label to be full, so each has the same value
as its primitive factor away from the pole. Linearity and the product
formula for normalized logarithms give `EulerLog` for $v_i$ with
coefficients $C(r_i)$. Every correction is one and every error is zero.

The literal continuation agrees with $\prod_i v_i$ on the strip,
hence also on $\Re s>1$ by analytic uniqueness. Thus $C(\sum_i r_i)$
gives the field logarithm. We can use $\sum_i r_i$ as `fixed` in
the [trace construction](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX03BlockTrace.lean).
For every $p\nmid n$, uniqueness of normalized coefficients and
the field series of Section 13 identify its value at $p\bmod n$
with the actual number of places of norm $p$. This step uses the
literal equality obtained from the list test.

In particular `TraceAt H L` is equivalent to `LiteralList H L` under
$M$. The existing cyclic and trace cases both supply literal lists
for residual objects. The remaining objects already have singletons.
Applying the converse to the resulting lists gives

$$
\texttt{MixedSupply}\ H
\iff M.\mathrm{Supply}
\iff M.\mathrm{Stages}.
$$

With one label per object this is equivalent to `∀ L, M.PowerReady L`
for that individual model. For blocks, `selected_mixed_of_stages M h`
supplies the WX-I03 input in the [joint applications](URH_JOINT_CLOSURE.md).
`selected_joint_stages` applies it directly to the joint grid and
order theorem, retaining the completions, grids, Grand image and
motivic orders as hypotheses. Section 17's zero inclusions alone
do not give this trace input. The outstanding arithmetic tasks are
to identify the actual selected blocks and exhibit a successful
stage for every selected object.

## 19. What the completely split primes determine

The [Euler model](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX03EulerRows.lean)
assigns to each selected object $L$ a positive integer $w_L$, a
function $V_L$ holomorphic on $\mathbb C\setminus\{1\}$ with a
`StripMatch` to $h_L$, and a sequence $a_L$ supported on prime
powers. Its Dirichlet series converges absolutely for $\Re s>1$ and

$$
V_L(s)=\exp\left(\sum_{m\ge 2} a_L(m)m^{-s}\right)
\qquad (\Re s>1).
$$

Fix a finite Galois extension $B/\mathbb Q$. It may be nonabelian.
The extra hypothesis `M.Over B` says that for each $L$, outside a
finite set of rational primes depending on $L$,

$$
p\text{ splits completely in } B \quad\Longrightarrow\quad a_L(p)=w_L.
$$

For example, the [place construction](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX03PlaceModel.lean)
uses a base field $k_L$ embedding in $B$ and local factors
$(1-\alpha_v(Nv)^{-s})^{-1}$ with $|\alpha_v|\le 1$. Supply the
Euler product, its continuation and the selected strip match. The
WX-01 place series gives the row

$$
a_L(m)=\sum_{(v,j):\,j\ge 1,\,(Nv)^j=m}\frac{\alpha_v^j}{j}.
$$

At a completely split prime of $B$ there are $[k_L:\mathbb Q]$
places of norm $p$ in $k_L$. If their parameters are one outside
a fixed finite set of exceptional places, take $w_L=[k_L:\mathbb Q]$.
A deleted place can be recorded by $\alpha_v=0$. Its coefficients
remain in the comparison with that value. No assumption on the
selected function outside the strip is needed.

**Capture of the target.** Write $b_K$ for the
[field row](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX03FieldLog.lean)
obtained by taking every parameter equal to one for $K$. Suppose
$b_K(p)=w$ for every completely split prime of $B$ outside a finite
set $E$. Then

$$
w=[K:\mathbb Q]\qquad\text{and}\qquad K\hookrightarrow_{\mathbb Q} B.
$$

To see this, embed both fields in a finite Galois field $T$.
Rational isomorphisms preserve the ideal series and therefore all
the normalized logarithmic coefficients. By the pole comparison of
Section 13 there is a prime outside $E$ splitting completely in $T$.
It splits in $K$ and $B$, giving the degree. Now every completely
split prime of $B$ outside $E$ gives $[K:\mathbb Q]$ places of norm
$p$ in $K$. The fundamental identity for ramification and inertia
forces complete splitting in $K$. To apply `Descent.le_of_splitting`,
also exclude the primes dividing the discriminant of the image of
$B$. Residue degree one in that image then suffices. The normal
core and pole argument of Section 13 gives the desired containment.
This [descent](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX03GaloisCapture.lean)
uses just the splitting class. It does not assert that all subfields
with the same zeta function are isomorphic.

**The list criterion.** For a proposed list $f$ of $k$ whole objects,
allowing repetitions, write $a_f=\sum_i a_{f(i)}$ and
$w_f=\sum_i w_{f(i)}$. Under `M.Over B`,

$$
\exists d,\ d.\mathrm{val}|_S=\prod_i h_{f(i)}
\quad\Longleftrightarrow\quad
\exists F\subseteq B,\quad a_f=b_F .
$$

Here $S$ denotes the critical strip and $F$ ranges over the
intermediate fields over $\mathbb Q$. For necessity, analytic
uniqueness extends the product identity off the pole. Uniqueness of
normalized logarithms gives coefficient equality for the original
target $K$. Take the union of the finitely many exceptional sets of
the list and apply capture with $w=w_f$. Replace $K$ by its image
$F$. Conversely, exponentiating the equal logarithms gives the
ideal series of $F$ on the right half-plane. The product of the
$V_{f(i)}$ itself supplies its continuation. Thus the
[test](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX03SplitModel.lean)
needs no prior choice of continuations for all candidate fields.
Every passing list satisfies

$$
1\le k\le w_f=[F:\mathbb Q],\qquad w_f\mid [B:\mathbb Q].
$$

An independent [pole test](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX03PoleCount.lean)
applies when $(r-1)^{d_L}V_L(r)$ has a finite nonzero limit as
$r\downarrow1$ for supplied $d_L\in\mathbb N$. Multiplying limits and
comparing with the nonzero Dedekind residue forces $\sum_i d_{f(i)}=1$.
If every $d_L$ is zero or one, exactly one occurrence has order one.
For [the trivial Hecke sector](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX03WholeFields.lean)
every literal provider has count one at every object, with no common
field hypothesis.

## 20. A small set of exact coefficient comparisons

Suppose there are $r$ distinct selected coefficient rows and $u$
intermediate fields of $B$. The latter set is finite by the primitive
element theorem. Form a matrix with the $r+u$ rows $a_L,b_F$, retaining
one copy of each selected row. Its columns $v_m$ are indexed by
integers $m\ge 0$. Columns off the prime powers vanish.

Select a maximal independent subfamily of the prime-power columns.
Its index set $P$ has at most $r+u$ elements. Each $v_m$ is a linear
combination of $v_j$ for $j\in P$. The [interpolation map](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX03LinearProbes.lean)
uses those coefficients and evaluates directly at the retained
indices. It reconstructs every original row, hence also any sum of
rows with any multiplicities. In particular,

$$
a_f=b_F\quad\Longleftrightarrow\quad
\forall j\in P,\ a_f(j)=b_F(j).
$$

The [source condition](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX03FieldProbes.lean)
`M.Sufficient B P` asks only for the spanning property. The bound is
on the number of indices. It gives no upper bound for the largest
index and no procedure for certifying the span from a finite prefix
alone. All comparisons use exact values.

## 21. Finding all lengths with repetitions

Use the vectors $x_L=(w_L,a_L|_P)$ and $y_F=([F:\mathbb Q],b_F|_P)$.
The available set $A=\{x_L\}$ is finite because identical rows have
the same width, as seen at one common split prime outside both
exceptional sets. Let $D=\{y_F\}$ and $d=[B:\mathbb Q]$. Compute

$$
R_0=\{0\},\qquad R_{j+1}=\{a+x:a\in A,\ x\in R_j\}.
$$

The [recursion](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX03SumSearch.lean)
stores at most $|A|^j$ sums at step $j$. For a designated $L$ keep
exactly the $k$ with

$$
1\le k\le d,\qquad (x_L+R_{k-1})\cap D\ne\varnothing.
$$

Any occurrence of $L$ can be [removed first](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX03AnchorSearch.lean).
Conversely put $L$ itself in front of representatives of the remaining
vectors. This works even if many objects have identical vectors.
When $P$ spans, the [result](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX03SplitSpectrum.lean)
`M.preview hf B P L` is exactly the set of attainable lengths.
If every set is nonempty, the [provider](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX03SplitProvider.lean)
uses the least length for each object and reads every $d$ literally.

**A repeated constituent.** At the level of finite tables, take the
permutation group on three letters. At the identity, a transposition
and a three-cycle, respectively, use the three rows
$1=(1,1,1)$, $\varepsilon=(1,-1,1)$ and $\rho=(2,0,-1)$.
The coset actions of subgroups of orders $6,3,2,1$ have rows
$1$, $1+\varepsilon$, $1+\rho$ and $1+\varepsilon+2\rho$.
For $\rho$ the attainable lengths are $\{2,4\}$. The length-four
case uses the same object twice. This calculation illustrates the
search on finite tables. Applying it to selected functions requires
the identifications and local coefficient comparisons above.

**Negative certificates.** At any finite set of indices, every
genuine list survives. Enlarging the index set can only remove
lengths. Take all prime powers up to $t$. Once $t$ includes a
spanning set, the answer is exact simultaneously for every object.
Thus, for finitely many distinct rows under `M.Over B`, failure of
the everywhere literal provider is equivalent to an empty result for
some object at some finite cutoff. The [prefix theorem](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX03PrefixSearch.lean)
requires no proof of spanning to reject. An unchanged answer across
several cutoffs does not certify success.

## 22. Different splitting fields for different objects

With `M.Local`, each object has its own finite Galois field and
exceptional set. Complete splitting passes down through a rational
embedding. Taking a common Galois extension for two fields therefore
preserves both conditions. [Induction](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX03LocalModel.lean)
gives one field for any finite part of the selected family. If the
set of distinct rows is finite, take just one representative per
row. The width is intrinsic by the same two-field argument, so the
resulting field works for the entire family.

In general, `M.Found L k` uses a finite set of actual selected
objects containing $L$, a common field and a sufficient column set
for that finite part. It requires the search to return $k$ there.
Any such witness gives a literal list in the full family. Conversely,
under `M.Local` take the objects of any literal list as the finite
part and apply Sections 19–21. This proves the
[local criterion](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX03LocalTests.lean)
`M.Found L k ↔ AtLength H L k`. Each successful witness already
supplies the splitting input for its designated object. Thus for
an arbitrary Euler model, success for every object is equivalent to
the conjunction of `M.Local` and existence of a literal provider.
Failure on one finite subfamily cannot exclude an additional
companion outside it.

For a [Dirichlet block](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX03BlockSplit.lean)
take the cyclotomic field at a multiple of the original moduli.
Outside the divisors of that level, complete splitting forces the
residue one and hence the block width as the first trace. At a
common level with finitely many rows the exact vector search gives
the same spectrum as the disjoint subgroup search of Section 15.

## 23. When the same list supplies a trace comparison

Fix $f$ of length $k$ and a target field $K$. Form just the list
columns $v_m=(a_{f(i)}(m))_i$, without field rows. The
[criterion](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX03SplitTrace.lean)
for a passing `TraceList` on these very objects and $K$ is

$$
a_f=b_K
\quad\text{and}\quad
\forall m,\quad v_m\in\operatorname{span}_{\mathbb C}\{v_p:p\text{ prime}\}.
$$

For necessity the corrections in a passing comparison are one.
By analytic uniqueness and normalized logarithms, the positive-index
coefficients are obtained by the common linear map on the trace
functions. Evaluation at any index is therefore a linear combination
of evaluations on the finite class set. Each class evaluation occurs
at a prime by `good_prime`. The zero column at index zero is automatic.

Conversely choose at most $k$ [prime columns](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX03PrimeBasis.lean)
spanning all columns. Use the chosen indices as the class set and
their row restrictions as the traces. Interpolation evaluates every
input function correctly at each chosen prime. With corrections one
and errors zero, the field row equality supplies the logarithm for
the sum of the traces. This constructs the abstract comparison with
no assertion that these indices identify actual Galois conjugacy classes.

**Selected scope.** In [the new target](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX03SplitCheck.lean)
`selected_search M h` takes an Euler model of the actual finite Hecke
family and a successful finite witness for every object. The joint
application `selected_joint_search` passes the literal provider directly
to `WX01.selected_joint_providers`, so the prime span condition is
unnecessary there. It retains the Grand completions, grids, image and
motivic orders. No such selected model or collection of witnesses
has been obtained. WX-03 and WX-I03 remain open.
