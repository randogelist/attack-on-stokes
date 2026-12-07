# C_LOCAL_1H native preflight, v2

Authorized worker: leaner-e-01. This isolated package exposes the bounded C/GMP preflight as the explicitly named Lake build target `cPreflightE01`. The current Test scheduler and installed toolchain are unchanged. No theorem proof is checked. No source dependency or new tool is installed.

- Sieve 1,000,000 indices in each of two odd candidate families, with a target bound of 100,000,000 and an internal 45-second sieve budget.
- Independently check the reported factor or survivor status for original Q41 and sparse Q12.
- Run exact GMP reference cross-checks and dense-residue modular squaring benchmarks, using the existing C algorithms.
- The entire C payload (including C compilation) is bounded by an external 90-second timeout, with two seconds termination grace. No full exponentiation function is present. No GPU backend or package installation is attempted.
- Log the measured time and projected full-test runtime, never treat a projection, a sieve survivor, a restored artifact or a Lake exit code alone as a measured complete primality test.
- Source is prepared and uncompiled at publication. A work-check receipt must contain the actual native benchmark lines and matching request/worker/source binding.

The target is isolated from the prime Lean modules and preserves existing caches and runner services. The target's own receipt is a local native build output. No artifacts are uploaded. The 90-second budget excludes scheduler wait, source checkout and ordinary Lake preparation.
