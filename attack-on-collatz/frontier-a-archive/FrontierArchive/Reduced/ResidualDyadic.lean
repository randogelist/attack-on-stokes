import FrontierArchive.Imports
set_option maxRecDepth 100000

namespace CollatzResidualDyadic

/-- Ordinary Collatz map, kept local so the arithmetic certificate is self-contained. -/
def C (n : Nat) : Nat := if n % 2 = 0 then n / 2 else 3 * n + 1

/-- Exact ordinary-clock iteration. -/
def iter : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => iter k (C n)

def HasDescent (n : Nat) : Prop := ∃ k, iter k n < n

/-- Exact affine Collatz block for residue 39 modulo 256. -/
theorem block_m256_r39 (t : Nat) :
    iter 13 (256 * t + 39) = 243 * t + 38 := by
  have s0 : C (256 * t + 39) = 768 * t + 118 := by
    unfold C
    split <;> omega
  have s1 : C (768 * t + 118) = 384 * t + 59 := by
    unfold C
    split <;> omega
  have s2 : C (384 * t + 59) = 1152 * t + 178 := by
    unfold C
    split <;> omega
  have s3 : C (1152 * t + 178) = 576 * t + 89 := by
    unfold C
    split <;> omega
  have s4 : C (576 * t + 89) = 1728 * t + 268 := by
    unfold C
    split <;> omega
  have s5 : C (1728 * t + 268) = 864 * t + 134 := by
    unfold C
    split <;> omega
  have s6 : C (864 * t + 134) = 432 * t + 67 := by
    unfold C
    split <;> omega
  have s7 : C (432 * t + 67) = 1296 * t + 202 := by
    unfold C
    split <;> omega
  have s8 : C (1296 * t + 202) = 648 * t + 101 := by
    unfold C
    split <;> omega
  have s9 : C (648 * t + 101) = 1944 * t + 304 := by
    unfold C
    split <;> omega
  have s10 : C (1944 * t + 304) = 972 * t + 152 := by
    unfold C
    split <;> omega
  have s11 : C (972 * t + 152) = 486 * t + 76 := by
    unfold C
    split <;> omega
  have s12 : C (486 * t + 76) = 243 * t + 38 := by
    unfold C
    split <;> omega
  simp only [iter, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12]

theorem descent_m256_r39 (t : Nat) :
    iter 13 (256 * t + 39) < 256 * t + 39 := by
  rw [block_m256_r39]
  omega

/-- Exact affine Collatz block for residue 175 modulo 256. -/
theorem block_m256_r175 (t : Nat) :
    iter 13 (256 * t + 175) = 243 * t + 167 := by
  have s0 : C (256 * t + 175) = 768 * t + 526 := by
    unfold C
    split <;> omega
  have s1 : C (768 * t + 526) = 384 * t + 263 := by
    unfold C
    split <;> omega
  have s2 : C (384 * t + 263) = 1152 * t + 790 := by
    unfold C
    split <;> omega
  have s3 : C (1152 * t + 790) = 576 * t + 395 := by
    unfold C
    split <;> omega
  have s4 : C (576 * t + 395) = 1728 * t + 1186 := by
    unfold C
    split <;> omega
  have s5 : C (1728 * t + 1186) = 864 * t + 593 := by
    unfold C
    split <;> omega
  have s6 : C (864 * t + 593) = 2592 * t + 1780 := by
    unfold C
    split <;> omega
  have s7 : C (2592 * t + 1780) = 1296 * t + 890 := by
    unfold C
    split <;> omega
  have s8 : C (1296 * t + 890) = 648 * t + 445 := by
    unfold C
    split <;> omega
  have s9 : C (648 * t + 445) = 1944 * t + 1336 := by
    unfold C
    split <;> omega
  have s10 : C (1944 * t + 1336) = 972 * t + 668 := by
    unfold C
    split <;> omega
  have s11 : C (972 * t + 668) = 486 * t + 334 := by
    unfold C
    split <;> omega
  have s12 : C (486 * t + 334) = 243 * t + 167 := by
    unfold C
    split <;> omega
  simp only [iter, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12]

theorem descent_m256_r175 (t : Nat) :
    iter 13 (256 * t + 175) < 256 * t + 175 := by
  rw [block_m256_r175]
  omega

/-- Exact affine Collatz block for residue 199 modulo 256. -/
theorem block_m256_r199 (t : Nat) :
    iter 13 (256 * t + 199) = 243 * t + 190 := by
  have s0 : C (256 * t + 199) = 768 * t + 598 := by
    unfold C
    split <;> omega
  have s1 : C (768 * t + 598) = 384 * t + 299 := by
    unfold C
    split <;> omega
  have s2 : C (384 * t + 299) = 1152 * t + 898 := by
    unfold C
    split <;> omega
  have s3 : C (1152 * t + 898) = 576 * t + 449 := by
    unfold C
    split <;> omega
  have s4 : C (576 * t + 449) = 1728 * t + 1348 := by
    unfold C
    split <;> omega
  have s5 : C (1728 * t + 1348) = 864 * t + 674 := by
    unfold C
    split <;> omega
  have s6 : C (864 * t + 674) = 432 * t + 337 := by
    unfold C
    split <;> omega
  have s7 : C (432 * t + 337) = 1296 * t + 1012 := by
    unfold C
    split <;> omega
  have s8 : C (1296 * t + 1012) = 648 * t + 506 := by
    unfold C
    split <;> omega
  have s9 : C (648 * t + 506) = 324 * t + 253 := by
    unfold C
    split <;> omega
  have s10 : C (324 * t + 253) = 972 * t + 760 := by
    unfold C
    split <;> omega
  have s11 : C (972 * t + 760) = 486 * t + 380 := by
    unfold C
    split <;> omega
  have s12 : C (486 * t + 380) = 243 * t + 190 := by
    unfold C
    split <;> omega
  simp only [iter, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12]

theorem descent_m256_r199 (t : Nat) :
    iter 13 (256 * t + 199) < 256 * t + 199 := by
  rw [block_m256_r199]
  omega

/-- Exact affine Collatz block for residue 79 modulo 256. -/
theorem block_m256_r79 (t : Nat) :
    iter 13 (256 * t + 79) = 243 * t + 76 := by
  have s0 : C (256 * t + 79) = 768 * t + 238 := by
    unfold C
    split <;> omega
  have s1 : C (768 * t + 238) = 384 * t + 119 := by
    unfold C
    split <;> omega
  have s2 : C (384 * t + 119) = 1152 * t + 358 := by
    unfold C
    split <;> omega
  have s3 : C (1152 * t + 358) = 576 * t + 179 := by
    unfold C
    split <;> omega
  have s4 : C (576 * t + 179) = 1728 * t + 538 := by
    unfold C
    split <;> omega
  have s5 : C (1728 * t + 538) = 864 * t + 269 := by
    unfold C
    split <;> omega
  have s6 : C (864 * t + 269) = 2592 * t + 808 := by
    unfold C
    split <;> omega
  have s7 : C (2592 * t + 808) = 1296 * t + 404 := by
    unfold C
    split <;> omega
  have s8 : C (1296 * t + 404) = 648 * t + 202 := by
    unfold C
    split <;> omega
  have s9 : C (648 * t + 202) = 324 * t + 101 := by
    unfold C
    split <;> omega
  have s10 : C (324 * t + 101) = 972 * t + 304 := by
    unfold C
    split <;> omega
  have s11 : C (972 * t + 304) = 486 * t + 152 := by
    unfold C
    split <;> omega
  have s12 : C (486 * t + 152) = 243 * t + 76 := by
    unfold C
    split <;> omega
  simp only [iter, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12]

theorem descent_m256_r79 (t : Nat) :
    iter 13 (256 * t + 79) < 256 * t + 79 := by
  rw [block_m256_r79]
  omega

/-- Exact affine Collatz block for residue 219 modulo 256. -/
theorem block_m256_r219 (t : Nat) :
    iter 13 (256 * t + 219) = 243 * t + 209 := by
  have s0 : C (256 * t + 219) = 768 * t + 658 := by
    unfold C
    split <;> omega
  have s1 : C (768 * t + 658) = 384 * t + 329 := by
    unfold C
    split <;> omega
  have s2 : C (384 * t + 329) = 1152 * t + 988 := by
    unfold C
    split <;> omega
  have s3 : C (1152 * t + 988) = 576 * t + 494 := by
    unfold C
    split <;> omega
  have s4 : C (576 * t + 494) = 288 * t + 247 := by
    unfold C
    split <;> omega
  have s5 : C (288 * t + 247) = 864 * t + 742 := by
    unfold C
    split <;> omega
  have s6 : C (864 * t + 742) = 432 * t + 371 := by
    unfold C
    split <;> omega
  have s7 : C (432 * t + 371) = 1296 * t + 1114 := by
    unfold C
    split <;> omega
  have s8 : C (1296 * t + 1114) = 648 * t + 557 := by
    unfold C
    split <;> omega
  have s9 : C (648 * t + 557) = 1944 * t + 1672 := by
    unfold C
    split <;> omega
  have s10 : C (1944 * t + 1672) = 972 * t + 836 := by
    unfold C
    split <;> omega
  have s11 : C (972 * t + 836) = 486 * t + 418 := by
    unfold C
    split <;> omega
  have s12 : C (486 * t + 418) = 243 * t + 209 := by
    unfold C
    split <;> omega
  simp only [iter, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12]

theorem descent_m256_r219 (t : Nat) :
    iter 13 (256 * t + 219) < 256 * t + 219 := by
  rw [block_m256_r219]
  omega

/-- Exact affine Collatz block for residue 95 modulo 256. -/
theorem block_m256_r95 (t : Nat) :
    iter 13 (256 * t + 95) = 243 * t + 91 := by
  have s0 : C (256 * t + 95) = 768 * t + 286 := by
    unfold C
    split <;> omega
  have s1 : C (768 * t + 286) = 384 * t + 143 := by
    unfold C
    split <;> omega
  have s2 : C (384 * t + 143) = 1152 * t + 430 := by
    unfold C
    split <;> omega
  have s3 : C (1152 * t + 430) = 576 * t + 215 := by
    unfold C
    split <;> omega
  have s4 : C (576 * t + 215) = 1728 * t + 646 := by
    unfold C
    split <;> omega
  have s5 : C (1728 * t + 646) = 864 * t + 323 := by
    unfold C
    split <;> omega
  have s6 : C (864 * t + 323) = 2592 * t + 970 := by
    unfold C
    split <;> omega
  have s7 : C (2592 * t + 970) = 1296 * t + 485 := by
    unfold C
    split <;> omega
  have s8 : C (1296 * t + 485) = 3888 * t + 1456 := by
    unfold C
    split <;> omega
  have s9 : C (3888 * t + 1456) = 1944 * t + 728 := by
    unfold C
    split <;> omega
  have s10 : C (1944 * t + 728) = 972 * t + 364 := by
    unfold C
    split <;> omega
  have s11 : C (972 * t + 364) = 486 * t + 182 := by
    unfold C
    split <;> omega
  have s12 : C (486 * t + 182) = 243 * t + 91 := by
    unfold C
    split <;> omega
  simp only [iter, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12]

theorem descent_m256_r95 (t : Nat) :
    iter 13 (256 * t + 95) < 256 * t + 95 := by
  rw [block_m256_r95]
  omega

/-- Exact affine Collatz block for residue 123 modulo 256. -/
theorem block_m256_r123 (t : Nat) :
    iter 13 (256 * t + 123) = 243 * t + 118 := by
  have s0 : C (256 * t + 123) = 768 * t + 370 := by
    unfold C
    split <;> omega
  have s1 : C (768 * t + 370) = 384 * t + 185 := by
    unfold C
    split <;> omega
  have s2 : C (384 * t + 185) = 1152 * t + 556 := by
    unfold C
    split <;> omega
  have s3 : C (1152 * t + 556) = 576 * t + 278 := by
    unfold C
    split <;> omega
  have s4 : C (576 * t + 278) = 288 * t + 139 := by
    unfold C
    split <;> omega
  have s5 : C (288 * t + 139) = 864 * t + 418 := by
    unfold C
    split <;> omega
  have s6 : C (864 * t + 418) = 432 * t + 209 := by
    unfold C
    split <;> omega
  have s7 : C (432 * t + 209) = 1296 * t + 628 := by
    unfold C
    split <;> omega
  have s8 : C (1296 * t + 628) = 648 * t + 314 := by
    unfold C
    split <;> omega
  have s9 : C (648 * t + 314) = 324 * t + 157 := by
    unfold C
    split <;> omega
  have s10 : C (324 * t + 157) = 972 * t + 472 := by
    unfold C
    split <;> omega
  have s11 : C (972 * t + 472) = 486 * t + 236 := by
    unfold C
    split <;> omega
  have s12 : C (486 * t + 236) = 243 * t + 118 := by
    unfold C
    split <;> omega
  simp only [iter, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12]

theorem descent_m256_r123 (t : Nat) :
    iter 13 (256 * t + 123) < 256 * t + 123 := by
  rw [block_m256_r123]
  omega

/-- Exact affine Collatz block for residue 923 modulo 1024. -/
theorem block_m1024_r923 (t : Nat) :
    iter 16 (1024 * t + 923) = 729 * t + 658 := by
  have s0 : C (1024 * t + 923) = 3072 * t + 2770 := by
    unfold C
    split <;> omega
  have s1 : C (3072 * t + 2770) = 1536 * t + 1385 := by
    unfold C
    split <;> omega
  have s2 : C (1536 * t + 1385) = 4608 * t + 4156 := by
    unfold C
    split <;> omega
  have s3 : C (4608 * t + 4156) = 2304 * t + 2078 := by
    unfold C
    split <;> omega
  have s4 : C (2304 * t + 2078) = 1152 * t + 1039 := by
    unfold C
    split <;> omega
  have s5 : C (1152 * t + 1039) = 3456 * t + 3118 := by
    unfold C
    split <;> omega
  have s6 : C (3456 * t + 3118) = 1728 * t + 1559 := by
    unfold C
    split <;> omega
  have s7 : C (1728 * t + 1559) = 5184 * t + 4678 := by
    unfold C
    split <;> omega
  have s8 : C (5184 * t + 4678) = 2592 * t + 2339 := by
    unfold C
    split <;> omega
  have s9 : C (2592 * t + 2339) = 7776 * t + 7018 := by
    unfold C
    split <;> omega
  have s10 : C (7776 * t + 7018) = 3888 * t + 3509 := by
    unfold C
    split <;> omega
  have s11 : C (3888 * t + 3509) = 11664 * t + 10528 := by
    unfold C
    split <;> omega
  have s12 : C (11664 * t + 10528) = 5832 * t + 5264 := by
    unfold C
    split <;> omega
  have s13 : C (5832 * t + 5264) = 2916 * t + 2632 := by
    unfold C
    split <;> omega
  have s14 : C (2916 * t + 2632) = 1458 * t + 1316 := by
    unfold C
    split <;> omega
  have s15 : C (1458 * t + 1316) = 729 * t + 658 := by
    unfold C
    split <;> omega
  simp only [iter, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15]

theorem descent_m1024_r923 (t : Nat) :
    iter 16 (1024 * t + 923) < 1024 * t + 923 := by
  rw [block_m1024_r923]
  omega

/-- Exact affine Collatz block for residue 287 modulo 1024. -/
theorem block_m1024_r287 (t : Nat) :
    iter 16 (1024 * t + 287) = 729 * t + 205 := by
  have s0 : C (1024 * t + 287) = 3072 * t + 862 := by
    unfold C
    split <;> omega
  have s1 : C (3072 * t + 862) = 1536 * t + 431 := by
    unfold C
    split <;> omega
  have s2 : C (1536 * t + 431) = 4608 * t + 1294 := by
    unfold C
    split <;> omega
  have s3 : C (4608 * t + 1294) = 2304 * t + 647 := by
    unfold C
    split <;> omega
  have s4 : C (2304 * t + 647) = 6912 * t + 1942 := by
    unfold C
    split <;> omega
  have s5 : C (6912 * t + 1942) = 3456 * t + 971 := by
    unfold C
    split <;> omega
  have s6 : C (3456 * t + 971) = 10368 * t + 2914 := by
    unfold C
    split <;> omega
  have s7 : C (10368 * t + 2914) = 5184 * t + 1457 := by
    unfold C
    split <;> omega
  have s8 : C (5184 * t + 1457) = 15552 * t + 4372 := by
    unfold C
    split <;> omega
  have s9 : C (15552 * t + 4372) = 7776 * t + 2186 := by
    unfold C
    split <;> omega
  have s10 : C (7776 * t + 2186) = 3888 * t + 1093 := by
    unfold C
    split <;> omega
  have s11 : C (3888 * t + 1093) = 11664 * t + 3280 := by
    unfold C
    split <;> omega
  have s12 : C (11664 * t + 3280) = 5832 * t + 1640 := by
    unfold C
    split <;> omega
  have s13 : C (5832 * t + 1640) = 2916 * t + 820 := by
    unfold C
    split <;> omega
  have s14 : C (2916 * t + 820) = 1458 * t + 410 := by
    unfold C
    split <;> omega
  have s15 : C (1458 * t + 410) = 729 * t + 205 := by
    unfold C
    split <;> omega
  simp only [iter, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15]

theorem descent_m1024_r287 (t : Nat) :
    iter 16 (1024 * t + 287) < 1024 * t + 287 := by
  rw [block_m1024_r287]
  omega

/-- Exact affine Collatz block for residue 423 modulo 1024. -/
theorem block_m1024_r423 (t : Nat) :
    iter 16 (1024 * t + 423) = 729 * t + 302 := by
  have s0 : C (1024 * t + 423) = 3072 * t + 1270 := by
    unfold C
    split <;> omega
  have s1 : C (3072 * t + 1270) = 1536 * t + 635 := by
    unfold C
    split <;> omega
  have s2 : C (1536 * t + 635) = 4608 * t + 1906 := by
    unfold C
    split <;> omega
  have s3 : C (4608 * t + 1906) = 2304 * t + 953 := by
    unfold C
    split <;> omega
  have s4 : C (2304 * t + 953) = 6912 * t + 2860 := by
    unfold C
    split <;> omega
  have s5 : C (6912 * t + 2860) = 3456 * t + 1430 := by
    unfold C
    split <;> omega
  have s6 : C (3456 * t + 1430) = 1728 * t + 715 := by
    unfold C
    split <;> omega
  have s7 : C (1728 * t + 715) = 5184 * t + 2146 := by
    unfold C
    split <;> omega
  have s8 : C (5184 * t + 2146) = 2592 * t + 1073 := by
    unfold C
    split <;> omega
  have s9 : C (2592 * t + 1073) = 7776 * t + 3220 := by
    unfold C
    split <;> omega
  have s10 : C (7776 * t + 3220) = 3888 * t + 1610 := by
    unfold C
    split <;> omega
  have s11 : C (3888 * t + 1610) = 1944 * t + 805 := by
    unfold C
    split <;> omega
  have s12 : C (1944 * t + 805) = 5832 * t + 2416 := by
    unfold C
    split <;> omega
  have s13 : C (5832 * t + 2416) = 2916 * t + 1208 := by
    unfold C
    split <;> omega
  have s14 : C (2916 * t + 1208) = 1458 * t + 604 := by
    unfold C
    split <;> omega
  have s15 : C (1458 * t + 604) = 729 * t + 302 := by
    unfold C
    split <;> omega
  simp only [iter, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15]

theorem descent_m1024_r423 (t : Nat) :
    iter 16 (1024 * t + 423) < 1024 * t + 423 := by
  rw [block_m1024_r423]
  omega

/-- Exact affine Collatz block for residue 815 modulo 1024. -/
theorem block_m1024_r815 (t : Nat) :
    iter 16 (1024 * t + 815) = 729 * t + 581 := by
  have s0 : C (1024 * t + 815) = 3072 * t + 2446 := by
    unfold C
    split <;> omega
  have s1 : C (3072 * t + 2446) = 1536 * t + 1223 := by
    unfold C
    split <;> omega
  have s2 : C (1536 * t + 1223) = 4608 * t + 3670 := by
    unfold C
    split <;> omega
  have s3 : C (4608 * t + 3670) = 2304 * t + 1835 := by
    unfold C
    split <;> omega
  have s4 : C (2304 * t + 1835) = 6912 * t + 5506 := by
    unfold C
    split <;> omega
  have s5 : C (6912 * t + 5506) = 3456 * t + 2753 := by
    unfold C
    split <;> omega
  have s6 : C (3456 * t + 2753) = 10368 * t + 8260 := by
    unfold C
    split <;> omega
  have s7 : C (10368 * t + 8260) = 5184 * t + 4130 := by
    unfold C
    split <;> omega
  have s8 : C (5184 * t + 4130) = 2592 * t + 2065 := by
    unfold C
    split <;> omega
  have s9 : C (2592 * t + 2065) = 7776 * t + 6196 := by
    unfold C
    split <;> omega
  have s10 : C (7776 * t + 6196) = 3888 * t + 3098 := by
    unfold C
    split <;> omega
  have s11 : C (3888 * t + 3098) = 1944 * t + 1549 := by
    unfold C
    split <;> omega
  have s12 : C (1944 * t + 1549) = 5832 * t + 4648 := by
    unfold C
    split <;> omega
  have s13 : C (5832 * t + 4648) = 2916 * t + 2324 := by
    unfold C
    split <;> omega
  have s14 : C (2916 * t + 2324) = 1458 * t + 1162 := by
    unfold C
    split <;> omega
  have s15 : C (1458 * t + 1162) = 729 * t + 581 := by
    unfold C
    split <;> omega
  simp only [iter, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15]

theorem descent_m1024_r815 (t : Nat) :
    iter 16 (1024 * t + 815) < 1024 * t + 815 := by
  rw [block_m1024_r815]
  omega

/-- Exact affine Collatz block for residue 575 modulo 1024. -/
theorem block_m1024_r575 (t : Nat) :
    iter 16 (1024 * t + 575) = 729 * t + 410 := by
  have s0 : C (1024 * t + 575) = 3072 * t + 1726 := by
    unfold C
    split <;> omega
  have s1 : C (3072 * t + 1726) = 1536 * t + 863 := by
    unfold C
    split <;> omega
  have s2 : C (1536 * t + 863) = 4608 * t + 2590 := by
    unfold C
    split <;> omega
  have s3 : C (4608 * t + 2590) = 2304 * t + 1295 := by
    unfold C
    split <;> omega
  have s4 : C (2304 * t + 1295) = 6912 * t + 3886 := by
    unfold C
    split <;> omega
  have s5 : C (6912 * t + 3886) = 3456 * t + 1943 := by
    unfold C
    split <;> omega
  have s6 : C (3456 * t + 1943) = 10368 * t + 5830 := by
    unfold C
    split <;> omega
  have s7 : C (10368 * t + 5830) = 5184 * t + 2915 := by
    unfold C
    split <;> omega
  have s8 : C (5184 * t + 2915) = 15552 * t + 8746 := by
    unfold C
    split <;> omega
  have s9 : C (15552 * t + 8746) = 7776 * t + 4373 := by
    unfold C
    split <;> omega
  have s10 : C (7776 * t + 4373) = 23328 * t + 13120 := by
    unfold C
    split <;> omega
  have s11 : C (23328 * t + 13120) = 11664 * t + 6560 := by
    unfold C
    split <;> omega
  have s12 : C (11664 * t + 6560) = 5832 * t + 3280 := by
    unfold C
    split <;> omega
  have s13 : C (5832 * t + 3280) = 2916 * t + 1640 := by
    unfold C
    split <;> omega
  have s14 : C (2916 * t + 1640) = 1458 * t + 820 := by
    unfold C
    split <;> omega
  have s15 : C (1458 * t + 820) = 729 * t + 410 := by
    unfold C
    split <;> omega
  simp only [iter, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15]

theorem descent_m1024_r575 (t : Nat) :
    iter 16 (1024 * t + 575) < 1024 * t + 575 := by
  rw [block_m1024_r575]
  omega

/-- Exact affine Collatz block for residue 583 modulo 1024. -/
theorem block_m1024_r583 (t : Nat) :
    iter 16 (1024 * t + 583) = 729 * t + 416 := by
  have s0 : C (1024 * t + 583) = 3072 * t + 1750 := by
    unfold C
    split <;> omega
  have s1 : C (3072 * t + 1750) = 1536 * t + 875 := by
    unfold C
    split <;> omega
  have s2 : C (1536 * t + 875) = 4608 * t + 2626 := by
    unfold C
    split <;> omega
  have s3 : C (4608 * t + 2626) = 2304 * t + 1313 := by
    unfold C
    split <;> omega
  have s4 : C (2304 * t + 1313) = 6912 * t + 3940 := by
    unfold C
    split <;> omega
  have s5 : C (6912 * t + 3940) = 3456 * t + 1970 := by
    unfold C
    split <;> omega
  have s6 : C (3456 * t + 1970) = 1728 * t + 985 := by
    unfold C
    split <;> omega
  have s7 : C (1728 * t + 985) = 5184 * t + 2956 := by
    unfold C
    split <;> omega
  have s8 : C (5184 * t + 2956) = 2592 * t + 1478 := by
    unfold C
    split <;> omega
  have s9 : C (2592 * t + 1478) = 1296 * t + 739 := by
    unfold C
    split <;> omega
  have s10 : C (1296 * t + 739) = 3888 * t + 2218 := by
    unfold C
    split <;> omega
  have s11 : C (3888 * t + 2218) = 1944 * t + 1109 := by
    unfold C
    split <;> omega
  have s12 : C (1944 * t + 1109) = 5832 * t + 3328 := by
    unfold C
    split <;> omega
  have s13 : C (5832 * t + 3328) = 2916 * t + 1664 := by
    unfold C
    split <;> omega
  have s14 : C (2916 * t + 1664) = 1458 * t + 832 := by
    unfold C
    split <;> omega
  have s15 : C (1458 * t + 832) = 729 * t + 416 := by
    unfold C
    split <;> omega
  simp only [iter, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15]

theorem descent_m1024_r583 (t : Nat) :
    iter 16 (1024 * t + 583) < 1024 * t + 583 := by
  rw [block_m1024_r583]
  omega

/-- Exact affine Collatz block for residue 975 modulo 1024. -/
theorem block_m1024_r975 (t : Nat) :
    iter 16 (1024 * t + 975) = 729 * t + 695 := by
  have s0 : C (1024 * t + 975) = 3072 * t + 2926 := by
    unfold C
    split <;> omega
  have s1 : C (3072 * t + 2926) = 1536 * t + 1463 := by
    unfold C
    split <;> omega
  have s2 : C (1536 * t + 1463) = 4608 * t + 4390 := by
    unfold C
    split <;> omega
  have s3 : C (4608 * t + 4390) = 2304 * t + 2195 := by
    unfold C
    split <;> omega
  have s4 : C (2304 * t + 2195) = 6912 * t + 6586 := by
    unfold C
    split <;> omega
  have s5 : C (6912 * t + 6586) = 3456 * t + 3293 := by
    unfold C
    split <;> omega
  have s6 : C (3456 * t + 3293) = 10368 * t + 9880 := by
    unfold C
    split <;> omega
  have s7 : C (10368 * t + 9880) = 5184 * t + 4940 := by
    unfold C
    split <;> omega
  have s8 : C (5184 * t + 4940) = 2592 * t + 2470 := by
    unfold C
    split <;> omega
  have s9 : C (2592 * t + 2470) = 1296 * t + 1235 := by
    unfold C
    split <;> omega
  have s10 : C (1296 * t + 1235) = 3888 * t + 3706 := by
    unfold C
    split <;> omega
  have s11 : C (3888 * t + 3706) = 1944 * t + 1853 := by
    unfold C
    split <;> omega
  have s12 : C (1944 * t + 1853) = 5832 * t + 5560 := by
    unfold C
    split <;> omega
  have s13 : C (5832 * t + 5560) = 2916 * t + 2780 := by
    unfold C
    split <;> omega
  have s14 : C (2916 * t + 2780) = 1458 * t + 1390 := by
    unfold C
    split <;> omega
  have s15 : C (1458 * t + 1390) = 729 * t + 695 := by
    unfold C
    split <;> omega
  simp only [iter, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15]

theorem descent_m1024_r975 (t : Nat) :
    iter 16 (1024 * t + 975) < 1024 * t + 975 := by
  rw [block_m1024_r975]
  omega

/-- Exact affine Collatz block for residue 347 modulo 1024. -/
theorem block_m1024_r347 (t : Nat) :
    iter 16 (1024 * t + 347) = 729 * t + 248 := by
  have s0 : C (1024 * t + 347) = 3072 * t + 1042 := by
    unfold C
    split <;> omega
  have s1 : C (3072 * t + 1042) = 1536 * t + 521 := by
    unfold C
    split <;> omega
  have s2 : C (1536 * t + 521) = 4608 * t + 1564 := by
    unfold C
    split <;> omega
  have s3 : C (4608 * t + 1564) = 2304 * t + 782 := by
    unfold C
    split <;> omega
  have s4 : C (2304 * t + 782) = 1152 * t + 391 := by
    unfold C
    split <;> omega
  have s5 : C (1152 * t + 391) = 3456 * t + 1174 := by
    unfold C
    split <;> omega
  have s6 : C (3456 * t + 1174) = 1728 * t + 587 := by
    unfold C
    split <;> omega
  have s7 : C (1728 * t + 587) = 5184 * t + 1762 := by
    unfold C
    split <;> omega
  have s8 : C (5184 * t + 1762) = 2592 * t + 881 := by
    unfold C
    split <;> omega
  have s9 : C (2592 * t + 881) = 7776 * t + 2644 := by
    unfold C
    split <;> omega
  have s10 : C (7776 * t + 2644) = 3888 * t + 1322 := by
    unfold C
    split <;> omega
  have s11 : C (3888 * t + 1322) = 1944 * t + 661 := by
    unfold C
    split <;> omega
  have s12 : C (1944 * t + 661) = 5832 * t + 1984 := by
    unfold C
    split <;> omega
  have s13 : C (5832 * t + 1984) = 2916 * t + 992 := by
    unfold C
    split <;> omega
  have s14 : C (2916 * t + 992) = 1458 * t + 496 := by
    unfold C
    split <;> omega
  have s15 : C (1458 * t + 496) = 729 * t + 248 := by
    unfold C
    split <;> omega
  simp only [iter, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15]

theorem descent_m1024_r347 (t : Nat) :
    iter 16 (1024 * t + 347) < 1024 * t + 347 := by
  rw [block_m1024_r347]
  omega

/-- Exact affine Collatz block for residue 735 modulo 1024. -/
theorem block_m1024_r735 (t : Nat) :
    iter 16 (1024 * t + 735) = 729 * t + 524 := by
  have s0 : C (1024 * t + 735) = 3072 * t + 2206 := by
    unfold C
    split <;> omega
  have s1 : C (3072 * t + 2206) = 1536 * t + 1103 := by
    unfold C
    split <;> omega
  have s2 : C (1536 * t + 1103) = 4608 * t + 3310 := by
    unfold C
    split <;> omega
  have s3 : C (4608 * t + 3310) = 2304 * t + 1655 := by
    unfold C
    split <;> omega
  have s4 : C (2304 * t + 1655) = 6912 * t + 4966 := by
    unfold C
    split <;> omega
  have s5 : C (6912 * t + 4966) = 3456 * t + 2483 := by
    unfold C
    split <;> omega
  have s6 : C (3456 * t + 2483) = 10368 * t + 7450 := by
    unfold C
    split <;> omega
  have s7 : C (10368 * t + 7450) = 5184 * t + 3725 := by
    unfold C
    split <;> omega
  have s8 : C (5184 * t + 3725) = 15552 * t + 11176 := by
    unfold C
    split <;> omega
  have s9 : C (15552 * t + 11176) = 7776 * t + 5588 := by
    unfold C
    split <;> omega
  have s10 : C (7776 * t + 5588) = 3888 * t + 2794 := by
    unfold C
    split <;> omega
  have s11 : C (3888 * t + 2794) = 1944 * t + 1397 := by
    unfold C
    split <;> omega
  have s12 : C (1944 * t + 1397) = 5832 * t + 4192 := by
    unfold C
    split <;> omega
  have s13 : C (5832 * t + 4192) = 2916 * t + 2096 := by
    unfold C
    split <;> omega
  have s14 : C (2916 * t + 2096) = 1458 * t + 1048 := by
    unfold C
    split <;> omega
  have s15 : C (1458 * t + 1048) = 729 * t + 524 := by
    unfold C
    split <;> omega
  simp only [iter, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15]

theorem descent_m1024_r735 (t : Nat) :
    iter 16 (1024 * t + 735) < 1024 * t + 735 := by
  rw [block_m1024_r735]
  omega

/-- Exact affine Collatz block for residue 999 modulo 1024. -/
theorem block_m1024_r999 (t : Nat) :
    iter 16 (1024 * t + 999) = 729 * t + 712 := by
  have s0 : C (1024 * t + 999) = 3072 * t + 2998 := by
    unfold C
    split <;> omega
  have s1 : C (3072 * t + 2998) = 1536 * t + 1499 := by
    unfold C
    split <;> omega
  have s2 : C (1536 * t + 1499) = 4608 * t + 4498 := by
    unfold C
    split <;> omega
  have s3 : C (4608 * t + 4498) = 2304 * t + 2249 := by
    unfold C
    split <;> omega
  have s4 : C (2304 * t + 2249) = 6912 * t + 6748 := by
    unfold C
    split <;> omega
  have s5 : C (6912 * t + 6748) = 3456 * t + 3374 := by
    unfold C
    split <;> omega
  have s6 : C (3456 * t + 3374) = 1728 * t + 1687 := by
    unfold C
    split <;> omega
  have s7 : C (1728 * t + 1687) = 5184 * t + 5062 := by
    unfold C
    split <;> omega
  have s8 : C (5184 * t + 5062) = 2592 * t + 2531 := by
    unfold C
    split <;> omega
  have s9 : C (2592 * t + 2531) = 7776 * t + 7594 := by
    unfold C
    split <;> omega
  have s10 : C (7776 * t + 7594) = 3888 * t + 3797 := by
    unfold C
    split <;> omega
  have s11 : C (3888 * t + 3797) = 11664 * t + 11392 := by
    unfold C
    split <;> omega
  have s12 : C (11664 * t + 11392) = 5832 * t + 5696 := by
    unfold C
    split <;> omega
  have s13 : C (5832 * t + 5696) = 2916 * t + 2848 := by
    unfold C
    split <;> omega
  have s14 : C (2916 * t + 2848) = 1458 * t + 1424 := by
    unfold C
    split <;> omega
  have s15 : C (1458 * t + 1424) = 729 * t + 712 := by
    unfold C
    split <;> omega
  simp only [iter, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15]

theorem descent_m1024_r999 (t : Nat) :
    iter 16 (1024 * t + 999) < 1024 * t + 999 := by
  rw [block_m1024_r999]
  omega

/-- Exact affine Collatz block for residue 367 modulo 1024. -/
theorem block_m1024_r367 (t : Nat) :
    iter 16 (1024 * t + 367) = 729 * t + 262 := by
  have s0 : C (1024 * t + 367) = 3072 * t + 1102 := by
    unfold C
    split <;> omega
  have s1 : C (3072 * t + 1102) = 1536 * t + 551 := by
    unfold C
    split <;> omega
  have s2 : C (1536 * t + 551) = 4608 * t + 1654 := by
    unfold C
    split <;> omega
  have s3 : C (4608 * t + 1654) = 2304 * t + 827 := by
    unfold C
    split <;> omega
  have s4 : C (2304 * t + 827) = 6912 * t + 2482 := by
    unfold C
    split <;> omega
  have s5 : C (6912 * t + 2482) = 3456 * t + 1241 := by
    unfold C
    split <;> omega
  have s6 : C (3456 * t + 1241) = 10368 * t + 3724 := by
    unfold C
    split <;> omega
  have s7 : C (10368 * t + 3724) = 5184 * t + 1862 := by
    unfold C
    split <;> omega
  have s8 : C (5184 * t + 1862) = 2592 * t + 931 := by
    unfold C
    split <;> omega
  have s9 : C (2592 * t + 931) = 7776 * t + 2794 := by
    unfold C
    split <;> omega
  have s10 : C (7776 * t + 2794) = 3888 * t + 1397 := by
    unfold C
    split <;> omega
  have s11 : C (3888 * t + 1397) = 11664 * t + 4192 := by
    unfold C
    split <;> omega
  have s12 : C (11664 * t + 4192) = 5832 * t + 2096 := by
    unfold C
    split <;> omega
  have s13 : C (5832 * t + 2096) = 2916 * t + 1048 := by
    unfold C
    split <;> omega
  have s14 : C (2916 * t + 1048) = 1458 * t + 524 := by
    unfold C
    split <;> omega
  have s15 : C (1458 * t + 524) = 729 * t + 262 := by
    unfold C
    split <;> omega
  simp only [iter, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15]

theorem descent_m1024_r367 (t : Nat) :
    iter 16 (1024 * t + 367) < 1024 * t + 367 := by
  rw [block_m1024_r367]
  omega

/-- Exact affine Collatz block for residue 507 modulo 1024. -/
theorem block_m1024_r507 (t : Nat) :
    iter 16 (1024 * t + 507) = 729 * t + 362 := by
  have s0 : C (1024 * t + 507) = 3072 * t + 1522 := by
    unfold C
    split <;> omega
  have s1 : C (3072 * t + 1522) = 1536 * t + 761 := by
    unfold C
    split <;> omega
  have s2 : C (1536 * t + 761) = 4608 * t + 2284 := by
    unfold C
    split <;> omega
  have s3 : C (4608 * t + 2284) = 2304 * t + 1142 := by
    unfold C
    split <;> omega
  have s4 : C (2304 * t + 1142) = 1152 * t + 571 := by
    unfold C
    split <;> omega
  have s5 : C (1152 * t + 571) = 3456 * t + 1714 := by
    unfold C
    split <;> omega
  have s6 : C (3456 * t + 1714) = 1728 * t + 857 := by
    unfold C
    split <;> omega
  have s7 : C (1728 * t + 857) = 5184 * t + 2572 := by
    unfold C
    split <;> omega
  have s8 : C (5184 * t + 2572) = 2592 * t + 1286 := by
    unfold C
    split <;> omega
  have s9 : C (2592 * t + 1286) = 1296 * t + 643 := by
    unfold C
    split <;> omega
  have s10 : C (1296 * t + 643) = 3888 * t + 1930 := by
    unfold C
    split <;> omega
  have s11 : C (3888 * t + 1930) = 1944 * t + 965 := by
    unfold C
    split <;> omega
  have s12 : C (1944 * t + 965) = 5832 * t + 2896 := by
    unfold C
    split <;> omega
  have s13 : C (5832 * t + 2896) = 2916 * t + 1448 := by
    unfold C
    split <;> omega
  have s14 : C (2916 * t + 1448) = 1458 * t + 724 := by
    unfold C
    split <;> omega
  have s15 : C (1458 * t + 724) = 729 * t + 362 := by
    unfold C
    split <;> omega
  simp only [iter, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15]

theorem descent_m1024_r507 (t : Nat) :
    iter 16 (1024 * t + 507) < 1024 * t + 507 := by
  rw [block_m1024_r507]
  omega

/-- The 13 residue classes left by the previous modulo-128 reduction. -/
def Initial13 (r : Nat) : Prop :=
  r % 128 = 27 ∨ r % 128 = 31 ∨ r % 128 = 39 ∨ r % 128 = 47 ∨ r % 128 = 63 ∨ r % 128 = 71 ∨ r % 128 = 79 ∨ r % 128 = 91 ∨ r % 128 = 95 ∨ r % 128 = 103 ∨ r % 128 = 111 ∨ r % 128 = 123 ∨ r % 128 = 127

/-- Seven new classes killed already at modulus 256. -/
def Closed256 (r : Nat) : Prop :=
  r % 256 = 39 ∨ r % 256 = 79 ∨ r % 256 = 95 ∨ r % 256 = 123 ∨ r % 256 = 175 ∨ r % 256 = 199 ∨ r % 256 = 219

/-- Twelve further classes killed at modulus 1024. -/
def Closed1024 (r : Nat) : Prop :=
  r % 1024 = 287 ∨ r % 1024 = 347 ∨ r % 1024 = 367 ∨ r % 1024 = 423 ∨ r % 1024 = 507 ∨ r % 1024 = 575 ∨ r % 1024 = 583 ∨ r % 1024 = 735 ∨ r % 1024 = 815 ∨ r % 1024 = 923 ∨ r % 1024 = 975 ∨ r % 1024 = 999

def Residual1024 (r : Nat) : Prop := Initial13 r ∧ ¬ Closed256 r ∧ ¬ Closed1024 r

/-- Explicit computable decidability instances for the finite residue predicates.
    Keeping these named makes finite kernel `decide` independent of predicate unfolding
    heuristics in Lean 4.33.  The file raises only the elaborator recursion budget. -/
instance instDecidableInitial13 : DecidablePred Initial13 := fun r => by
  unfold Initial13
  infer_instance

instance instDecidableClosed256 : DecidablePred Closed256 := fun r => by
  unfold Closed256
  infer_instance

instance instDecidableClosed1024 : DecidablePred Closed1024 := fun r => by
  unfold Closed1024
  infer_instance

instance instDecidableResidual1024 : DecidablePred Residual1024 := fun r => by
  unfold Residual1024
  infer_instance

theorem residual1024_card :
    ((Finset.range 1024).filter Residual1024).card = 64 := by
  decide

theorem initial13_lifts_card :
    ((Finset.range 1024).filter Initial13).card = 104 := by
  decide

theorem newly_closed_lifts_card :
    ((Finset.range 1024).filter (fun r => Initial13 r ∧ (Closed256 r ∨ Closed1024 r))).card = 40 := by
  decide


/-- One-step shortcut Collatz map: every step consumes exactly one factor of two. -/
def T (n : Nat) : Nat := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- Number of odd shortcut inputs among the first `k` shortcut steps. -/
def oddCount : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n => (if n % 2 = 1 then 1 else 0) + oddCount k (T n)

/-- On the original 13-class carrier modulo 256, the first new closure layer
    is exactly the weight-five shortcut-parity layer at depth eight. -/
theorem closed256_iff_oddCount8_eq5 :
    ∀ r : Fin 256, Initial13 r.1 → (Closed256 r.1 ↔ oddCount 8 r.1 = 5) := by
  decide

/-- After removing the depth-eight closure layer, the modulo-1024 closure layer
    is exactly the weight-six shortcut-parity layer at depth ten. -/
theorem closed1024_iff_oddCount10_eq6_after256 :
    ∀ r : Fin 1024, Initial13 r.1 → ¬ Closed256 r.1 →
      (Closed1024 r.1 ↔ oddCount 10 r.1 = 6) := by
  decide

/-- Every surviving modulo-1024 residue is a heavy shortcut-parity prefix. -/
theorem residual1024_heavy10 :
    ∀ r : Fin 1024, Residual1024 r.1 → 7 ≤ oddCount 10 r.1 := by
  decide

/-- The residual carrier is already heavy at depth eight as well. -/
theorem residual1024_heavy8 :
    ∀ r : Fin 1024, Residual1024 r.1 → 6 ≤ oddCount 8 r.1 := by
  decide

/-- Every listed modulo-256 certificate gives actual strict descent. -/
theorem closed256_progression_hasDescent (r t : Nat)
    (h : r = 39 ∨ r = 79 ∨ r = 95 ∨ r = 123 ∨ r = 175 ∨ r = 199 ∨ r = 219) :
    HasDescent (256 * t + r) := by
  rcases h with h | h | h | h | h | h | h <;> subst r
  · exact ⟨13, descent_m256_r39 t⟩
  · exact ⟨13, descent_m256_r79 t⟩
  · exact ⟨13, descent_m256_r95 t⟩
  · exact ⟨13, descent_m256_r123 t⟩
  · exact ⟨13, descent_m256_r175 t⟩
  · exact ⟨13, descent_m256_r199 t⟩
  · exact ⟨13, descent_m256_r219 t⟩

/-- Every listed modulo-1024 certificate gives actual strict descent. -/
theorem closed1024_progression_hasDescent (r t : Nat)
    (h : r = 287 ∨ r = 347 ∨ r = 367 ∨ r = 423 ∨ r = 507 ∨ r = 575 ∨ r = 583 ∨ r = 735 ∨ r = 815 ∨ r = 923 ∨ r = 975 ∨ r = 999) :
    HasDescent (1024 * t + r) := by
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h <;> subst r
  · exact ⟨16, descent_m1024_r287 t⟩
  · exact ⟨16, descent_m1024_r347 t⟩
  · exact ⟨16, descent_m1024_r367 t⟩
  · exact ⟨16, descent_m1024_r423 t⟩
  · exact ⟨16, descent_m1024_r507 t⟩
  · exact ⟨16, descent_m1024_r575 t⟩
  · exact ⟨16, descent_m1024_r583 t⟩
  · exact ⟨16, descent_m1024_r735 t⟩
  · exact ⟨16, descent_m1024_r815 t⟩
  · exact ⟨16, descent_m1024_r923 t⟩
  · exact ⟨16, descent_m1024_r975 t⟩
  · exact ⟨16, descent_m1024_r999 t⟩

end CollatzResidualDyadic
