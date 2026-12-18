# FDSP2 ordinary germs + P-admission => OZDI

**Target:** numerical odd-zeta derivative algebraic independence (OZDI)  
**Branch:** `main`  
**Mode:** discussion derivation / proposed integration note  
**Status:** on-paper conditional route; combined source integration and native verification pending

## 1. Frozen endpoints

Put
[
Z_{k,m}:=zeta^{(m)}(2k+3),qquad k,min\mathbb N.
]
Let (mathrm{Relation}(P)) mean (P(Z)=0), for a nonzero-or-zero polynomial
(Pin\mathbb Q[X_{k,m}:k,m\in\mathbb N]) with finite support.

For each such (P), define its evaluated gradient
[
a_{k,m}(P):=
\left.\frac{\partial P}{\partial X_{k,m}}\right|_{X=Z}.
]
Only finitely many (a_{k,m}(P)) are nonzero.

The canonical OZDI coefficient sequence and P-functional are
[
b_P(N)=\sum_{k,m}a_{k,m}(P)
\frac{(-\log(N+1))^m}{(N+1)^{2k+3}},
\qquad
H_P(z)=\sum_{N\geq0}\frac{b_P(N)}{1-z/(N+1)^2}.
]

Write **P-admission** for the relation-sensitive implication
[
\mathrm{Relation}(P)\Longrightarrow H_P\equiv0.
\tag{PA}
]
This is the input used by this route. It must not be confused with the reverse
implication or silently treated as an unconditional theorem unless its
evidence record supports that status.

The FDSP₂ ordinary-germ endpoint supplies algebraic independence over
\(\mathbb C\) of the family containing
[
s\longmapsto L^{(m)}(s+h,\chi)
]
for primitive characters \(\chi\), complex shifts \(h\), and all
\(m\in\mathbb N\). Its trivial-character subfamily includes
[
s\longmapsto\zeta^{(m)}(s+2k+3).
\tag{FD}
]

## 2. Exact coefficient/Dirichlet-series identity

Define the finite linear combination of ordinary germs
[
G_P(s):=\sum_{k,m}a_{k,m}(P)\,
\zeta^{(m)}(s+2k+3).
]

For sufficiently large \(\operatorname{Re}s\), the Dirichlet series for
each derivative converges absolutely, and the finite sum can be interchanged
with the series:
[
\begin{aligned}
G_P(s)
&=\sum_{k,m}a_{k,m}(P)
  \sum_{n\geq1}\frac{(-\log n)^m}{n^{s+2k+3}}\\
&=\sum_{n\geq1}\frac{1}{n^s}
  \sum_{k,m}a_{k,m}(P)
  \frac{(-\log n)^m}{n^{2k+3}}\\
&=\boxed{\sum_{n\geq1}b_P(n-1)n^{-s}}.
\end{aligned}
\tag{1}
]

Thus the OZDI P-coefficients are exactly the Dirichlet coefficients of the
FDSP₂ ordinary-germ combination, with the index conversion \(n=N+1\).
No character twist, deformation parameter, or prime restriction is needed
for this identity.

## 3. P-admission forces the ordinary-germ combination to vanish

Assume \(\mathrm{Relation}(P)\). By (PA), \(H_P(z)=0\) on its domain.

The square-pole boundary extraction gives, for every \(N\geq0\),
[
\lim_{y\downarrow0}
yH_P((N+1)^2+iy)
=i(N+1)^2b_P(N).
\tag{2}
]
The limit is justified by the existing coefficient summability and
off-diagonal kernel estimate in the OZDI P-functional spine.

Since the left side is zero, (2) yields
[
b_P(N)=0\qquad\forall N\geq0.
\tag{3}
]
Substituting (3) into (1) gives
[
G_P(s)=0
]
on a sufficiently far right half-plane. Therefore the corresponding
right-half-plane germ is zero.

## 4. FDSP₂ ordinary-germ independence forces the gradient to vanish

The combination \(G_P\) is a finite \(\mathbb C\)-linear combination
of distinct members of the FDSP₂ trivial-character ordinary subfamily (FD).

Algebraic independence of a family over \(\mathbb C\) implies its
\(\mathbb C\)-linear independence: a nontrivial finite linear relation
would itself be a nonzero polynomial relation of degree one.

Consequently,
[
G_P\equiv0
\Longrightarrow
a_{k,m}(P)=0\quad\forall(k,m).
\tag{4}
]

This uses the ordinary-germ theorem, not the full deformed family and not
the generic FDSN arithmetic-function endpoint. The exact FDSP₂ declaration
and its ordinary subfamily restriction must be imported from the pinned
source revision.

## 5. Minimal-relation contradiction

Suppose OZDI fails. Choose a nonzero polynomial relation \(P(Z)=0\) of
minimal total degree.

In characteristic zero, not all evaluated partial derivatives can vanish.
Indeed, if every evaluated partial derivative vanished, a nonzero formal
partial derivative of \(P\) would be a lower-degree polynomial relation;
a nonconstant polynomial over \(\mathbb Q\) has a nonzero formal partial
derivative. A nonzero constant cannot be a relation.

Hence
[
\exists(k,m):a_{k,m}(P)\ne0.
\tag{5}
]
But P-admission, (2), and FDSP₂ ordinary-germ independence imply (4), a
contradiction.

Therefore:
[
\boxed{\mathrm{FDSP2}_{\mathrm{ordinary}}
\; +\; \mathrm{P\text{-}Admission}
\;\Longrightarrow\; \mathrm{OZDI}.}
\]

The converse \(\mathrm{OZDI}\Rightarrow\mathrm{P\text{-}Admission}\)
is immediate: under OZDI, evaluation on the \(Z_{k,m}\) family is
injective, so a polynomial relation is the zero polynomial; its gradient,
all \(b_P(N)\), and \(H_P\) vanish. Thus, with the same definitions,
[
\boxed{\mathrm{OZDI}\iff\mathrm{P\text{-}Admission}}
]
provided the P-admission implication and the analytic boundary extraction
are established at the stated scope.

## 6. What this route does and does not use

**Used:**
- relation-sensitive P-admission (PA);
- the canonical P-functional and its square-pole boundary extraction;
- the FDSP₂ ordinary trivial-character germ subfamily;
- minimal-degree polynomial descent in characteristic zero.

**Not required:**
- Royal Court identities or CS01–CS07;
- inversion of the infinite Royal Court triangular deformation;
- the FDSP₂ deformation at \(t=0\);
- a prime-indexed coefficient witness;
- the generic FDSN arithmetic-function algebraic-independence theorem;
- RH as an additional premise, if P-admission itself is supplied.

**Important distinction:** FDSP₂ germ independence alone does not imply numerical
OZDI. The transfer above works because P-admission first forces the
relation-dependent P-functional to vanish; its boundary residues then force
the exact Dirichlet coefficients to vanish, producing a zero ordinary germ.
This is the missing bridge and avoids an unjustified specialization of germ
independence to numerical values.

## 7. Integration and evidence gates

1. Reconcile the exact current declarations for the P-admission implication,
   coefficient summability, and scaled square-boundary limit.
2. Import the FDSP₂ ordinary-germ theorem and prove the injective reindexing
   from \((k,m)\) to the trivial-character ordinary labels.
3. Prove (1) in Lean, including the half-plane convergence and coefficient
   index shift.
4. Compose (PA), (2), (1), and ordinary-germ linear independence.
5. Compile the exact combined target on the authorized native E worker.
6. Run a declaration-level axiom audit and reconcile the request-bound
   FINISHED result. A successful build alone is a work pass, not final
   certification.

No combined Lean theorem, native result, or evidence promotion is claimed
by this note.
