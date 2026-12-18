> SCOPE NOTICE: These identities support the restricted FDSP₂ PARTIAL_SCHANUEL
> +1 route. The differential Ax chain below is optional for classical
> SCHANUEL and is not the universal proof spine. See
> [../SCHANUEL/README.md](../SCHANUEL/README.md).

# PARTIAL_SCHANUEL — base identities

## 1. FDSP₂ arithmetic deformation

For an admissible code c, the source uses

  A_c(u) = 1 + sum_{j >= 0} c(j) u^(j+1) / (b^(3^(j+2)) + 1).

In the untwisted zeta case,

  F_{A_c}(s,t) = sum_{n >= 1} A_c(t/n^2) n^(-s).

For Re(s) > 1 and fixed t > 0 this is the parent analytic object. The source also defines the mixed derivative rows

  f_(h,t,m,ell)(s)
    = (d/ds)^m [ (d/dt)^ell F_{A_c}(s+h,t) ] at t = lambda,

where h is complex, lambda > 0, and m, ell are natural numbers including zero.

## 2. Selected branch orbit

Fix rho > 0 and lambda > 0. Set

  h_k = rho log(rho) + 2 pi i k rho,       k in N,
  f_k(s) = F_{A_c}(s + h_k, lambda).

Then h_k are pairwise distinct and

  h_(k+1) - h_k = 2 pi i rho.

Also

  Re(s + h_k) = Re(s) + rho log(rho),

so every f_k is holomorphic on the same connected half-plane

  D_rho = {s : Re(s) > 1 - rho log(rho)}.

The branch identity behind this indexing is

  exp(h_k) = rho^rho exp(2 pi i k rho).

If rho is irrational, these exponentiated branch values are pairwise distinct. This optional condition is not needed for the FDSP₂ independence argument: pairwise distinctness of the shifts h_k is sufficient.

## 3. FDSP₂ germ independence

The source theorem FDSP2_HYPERTRANSCENDENCE_GERMS gives algebraic independence over C of the entire indexed family

  Sum.elim (fun j => germ (jetValue untwisted ... j)) baseGerm.

For fixed admissible code, the selected f_k are a subfamily: their labels have shift h_k, dilation lambda, and derivative orders m = ell = 0.

Therefore, for every nonempty finite I subset N,

  {f_k : k in I}

is algebraically independent over C as right-half-plane germs.

In particular, no nonzero affine C-linear combination of the selected functions is constant. Hence the f_k are Q-linearly independent modulo the constant field C.

Important source distinction: this is a theorem declaration and proof candidate in the current repository source. The FDSP₂ README says the candidate has not been submitted to a native worker. This downstream package does not change that evidence status.

## 4. Differential field

Let M(D_rho) be the field of meromorphic functions on D_rho, with derivation

  d/ds : M(D_rho) -> M(D_rho).

Since D_rho is connected, its field of constants is exactly C.

The analytic representatives f_k and exp(f_k) belong to M(D_rho). The germ independence transfers to algebraic independence of the corresponding analytic functions on D_rho: an identity on D_rho would induce the same identity of right-half-plane germs.

## 5. Ax differential Schanuel input

Use the one-derivation form of Ax's differential Schanuel theorem:

Let (K, d) be a differential field of characteristic zero with algebraically closed constant field C. If y_1,...,y_n in K are linearly independent over Q modulo C, then

  trdeg_C C(y_1,...,y_n, exp(y_1),...,exp(y_n)) >= n + 1.

Reference:
J. Ax, “On Schanuel's Conjectures,” Annals of Mathematics (2), 93 (1971), 252–268.

The exact theorem formulation and hypotheses must be checked against the chosen published statement during formalization. The intended application is K = M(D_rho), d/ds, y_i = f_i for a finite selection.

## 6. Numerical specialization lemma

Let D be a connected open subset of C and let g_1,...,g_r be holomorphic functions on D that are algebraically independent over C.

For every nonzero P in Q[X_1,...,X_r], the holomorphic function P(g_1,...,g_r) is not identically zero. Its zero set is discrete and therefore countable.

Since Q[X_1,...,X_r] is countable, there is a countable exceptional set E_Pol such that, for every s_0 outside E_Pol,

  g_1(s_0),...,g_r(s_0)

are algebraically independent over Q.

The same argument applies to a nonzero rational linear combination of the f_k. Taking the union over the countably many finite index sets, rational coefficient vectors, and polynomials gives one countable exceptional set for the whole countable family.

## 7. Exact finite conclusion

For nonempty finite I = {k_1,...,k_n}, Ax gives

  trdeg_C C(f_(k_1),...,f_(k_n),
             exp(f_(k_1)),...,exp(f_(k_n))) >= n+1.

Among the 2n displayed analytic functions, choose n+1 algebraically independent ones. Apply the numerical specialization lemma to that finite subfamily.

After excluding the countable union of exceptional zero sets, the corresponding n+1 numerical values are algebraically independent over Q. Therefore

  trdeg_Q Q(z_k, exp(z_k) : k in I) >= n+1.

Separately exclude zeros of all nonzero rational linear combinations of the f_k. Then the numerical tuple (z_k) is Q-linearly independent.

## 8. Infinite conclusion

There are countably many generators z_k and exp(z_k), so the generated field has transcendence degree at most aleph_0.

The finite lower bounds are unbounded as |I| increases. Hence the infinite generated field has transcendence degree at least every finite integer, and therefore at least aleph_0.

Thus its transcendence degree is exactly aleph_0.