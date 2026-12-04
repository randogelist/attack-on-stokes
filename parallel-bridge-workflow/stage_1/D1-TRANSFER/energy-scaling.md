# Why the energy norms alone cannot give the transfer estimate

Fix d >= 3, a fixed finite horizon H, and a nonzero smooth divergence-free compactly supported vector field f on the unit ball. For example, take the first two components of f to be the two perpendicular derivatives of a smooth compactly supported scalar, with the other components zero. Choose a nonzero smooth time function eta supported in (1,2). For large lambda define
    v_lambda(t,x) = lambda^(d/2) eta(lambda^2 t) f(lambda (x-x0)).
Its time support is inside (0,H). Place x0 strictly inside a fixed cube. These fields are admissible as spatial test fields on that cube or on a torus containing it, with zero mean on the torus because each component is a compactly supported derivative.

A change of variables gives constants independent of lambda for both ||v_lambda||_(L^infinity_t L^2_x) and ||grad v_lambda||_(L^2_t L^2_x). For the first norm the factor lambda^(d/2) cancels the spatial Jacobian. For the second, the spatial derivative adds lambda and the L^2 time norm contributes lambda^(-1). On the fixed cube,
    ||v_lambda||_(L^4_t L^(2d)_x)
      = lambda^((d-2)/2) ||eta||_4 ||f||_(2d).
The cube contains the full support for all sufficiently large lambda. Consequently the energy-class norms cannot by themselves supply a finite uniform Serrin bound even on a single cube. The exponent vanishes in d = 2, consistent with the separate Ladyzhenskaya estimate for that case.

The fields are test functions. Their concentration rules out an estimate derived solely from control of those two norms. Any use of periodic or whole-space global regularity to bound the actual comparison sequence needs additional quantitative information about solutions.

## Global energy of localizations of periodic data

Fix a nonzero admissible periodic field in any positive dimension. Every sequence of native whole-space Schwartz data that converges pointwise to its periodic lift has initial kinetic energies tending to infinity. This includes cutoffs that agree with the lift on expanding balls. The lift has the same energy on every integer translate of a fundamental cell. That common energy is positive because the lift is continuous and nonzero. Summing over the lattice gives infinite whole-space energy, and Fatou's lemma passes the lower bound to the approximating sequence.

For a finite periodic maximal front the initial field must be nonzero, since the zero datum has an explicit global periodic solution in every dimension. Applied at time zero, the result forces **every** sequence of global energy caps for the localized whole-space solutions to tend to infinity, even when each solution is globally regular. An argument using these global caps must account for their growth along the sequence. Divergence of the global caps leaves the transfer implication open. [Lean theorem](FiniteFrontTransfer.lean) · [Historical native verification](finite-front-lean-receipt_done.txt)
