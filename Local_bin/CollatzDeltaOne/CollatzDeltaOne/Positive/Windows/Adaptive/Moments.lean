import CollatzDeltaOne.Positive.Windows.Adaptive.Induction

/-!
Start at order one using the elementary binomial atom estimate.
Each subsequent row gives the cutoff exponent and the two block
lengths in pairs. All multiplier bounds are rational.
-/
noncomputable section
namespace CollatzDeltaOne.Positive.Windows.Adaptive
open CollatzDeltaOne.Positive.Trimmed.Optimized.Cross
open CollatzDeltaOne.Positive.Trimmed.Optimized
open Filter Topology
open CollatzDeltaOne.Positive.TowardOne.Fan
open CollatzDeltaOne.Positive.TowardOne
open Finset CollatzUniformPrefixBound CollatzUniformPrefixBound.Carry
open CollatzDeltaOne.Positive.TowardOne.Window
open scoped Classical Real
set_option autoImplicit false
set_option maxHeartbeats 9600000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4000
open CollatzDeltaOne.Positive.Effective


private theorem row8 : Eighth.Stage 8 120 := by
  refine build 28 4 6 (101/50) (49/10) (by unfold Plan; decide) (by norm_num [Price]) ?_
  intro h z _ t i j _ hi
  rw [Eighth.root_eight (by positivity), show (120:ℕ) = 8*15 by decide,
    pow_mul, Eighth.root_eight (by norm_num)]
  exact Staged.atom_below 14 h z t i j hi

private theorem row9 : Eighth.Stage 9 147 :=
  advance row8 27 4 6 (2205569 / 1000000) (5976827 / 1000000)
    (by unfold Plan; decide) (by norm_num [Price])

private theorem row10 : Eighth.Stage 10 174 :=
  advance row9 27 4 6 (2408183 / 1000000) (7290296 / 1000000)
    (by unfold Plan; decide) (by norm_num [Price])

private theorem row11 : Eighth.Stage 11 201 :=
  advance row10 27 4 6 (2629410 / 1000000) (8892414 / 1000000)
    (by unfold Plan; decide) (by norm_num [Price])

private theorem row12 : Eighth.Stage 12 228 :=
  advance row11 27 4 7 (2870961 / 1000000) (10846614 / 1000000)
    (by unfold Plan; decide) (by norm_num [Price])

private theorem row13 : Eighth.Stage 13 255 :=
  advance row12 27 5 7 (3134701 / 1000000) (13230269 / 1000000)
    (by unfold Plan; decide) (by norm_num [Price])

private theorem row14 : Eighth.Stage 14 282 :=
  advance row13 27 5 7 (3422670 / 1000000) (16137757 / 1000000)
    (by unfold Plan; decide) (by norm_num [Price])

private theorem row15 : Eighth.Stage 15 309 :=
  advance row14 27 5 8 (3737094 / 1000000) (19684196 / 1000000)
    (by unfold Plan; decide) (by norm_num [Price])

private theorem row16 : Eighth.Stage 16 336 :=
  advance row15 27 5 8 (4080401 / 1000000) (24010002 / 1000000)
    (by unfold Plan; decide) (by norm_num [Price])

private theorem row17 : Eighth.Stage 17 363 :=
  advance row16 27 5 8 (4455247 / 1000000) (29286447 / 1000000)
    (by unfold Plan; decide) (by norm_num [Price])

private theorem row18 : Eighth.Stage 18 392 :=
  advance row17 29 5 9 (4864528 / 1000000) (35722447 / 1000000)
    (by unfold Plan; decide) (by norm_num [Price])

private theorem row19 : Eighth.Stage 19 421 :=
  advance row18 29 5 9 (5311408 / 1000000) (43572824 / 1000000)
    (by unfold Plan; decide) (by norm_num [Price])

private theorem row20 : Eighth.Stage 20 450 :=
  advance row19 29 6 9 (5799340 / 1000000) (53148402 / 1000000)
    (by unfold Plan; decide) (by norm_num [Price])

private theorem row21 : Eighth.Stage 21 479 :=
  advance row20 29 6 9 (6332095 / 1000000) (64828313 / 1000000)
    (by unfold Plan; decide) (by norm_num [Price])

private theorem row22 : Eighth.Stage 22 512 :=
  advance row21 33 6 10 (6913793 / 1000000) (79075005 / 1000000)
    (by unfold Plan; decide) (by norm_num [Price])

private theorem row23 : Eighth.Stage 23 545 :=
  advance row22 33 6 10 (7548928 / 1000000) (96452555 / 1000000)
    (by unfold Plan; decide) (by norm_num [Price])

private theorem row24 : Eighth.Stage 24 578 :=
  advance row23 33 6 10 (8242410 / 1000000) (117649002 / 1000000)
    (by unfold Plan; decide) (by norm_num [Price])

private theorem row25 : Eighth.Stage 25 615 :=
  advance row24 37 6 11 (8999598 / 1000000) (143503586 / 1000000)
    (by unfold Plan; decide) (by norm_num [Price])

private theorem row26 : Eighth.Stage 26 652 :=
  advance row25 37 6 11 (9826345 / 1000000) (175039984 / 1000000)
    (by unfold Plan; decide) (by norm_num [Price])

private theorem row27 : Eighth.Stage 27 689 :=
  advance row26 37 7 11 (10729042 / 1000000) (213506830 / 1000000)
    (by unfold Plan; decide) (by norm_num [Price])

private theorem row28 : Eighth.Stage 28 730 :=
  advance row27 41 7 12 (11714664 / 1000000) (260427165 / 1000000)
    (by unfold Plan; decide) (by norm_num [Price])

private theorem row29 : Eighth.Stage 29 771 :=
  advance row28 41 7 12 (12790831 / 1000000) (317658728 / 1000000)
    (by unfold Plan; decide) (by norm_num [Price])

private theorem row30 : Eighth.Stage 30 812 :=
  advance row29 41 7 12 (13965860 / 1000000) (387467519 / 1000000)
    (by unfold Plan; decide) (by norm_num [Price])

private theorem row31 : Eighth.Stage 31 857 :=
  advance row30 45 7 13 (15248833 / 1000000) (472617514 / 1000000)
    (by unfold Plan; decide) (by norm_num [Price])

private theorem row32 : Eighth.Stage 32 902 :=
  advance row31 45 7 13 (16649666 / 1000000) (576480102 / 1000000)
    (by unfold Plan; decide) (by norm_num [Price])

private theorem row33 : Eighth.Stage 33 947 :=
  advance row32 45 7 13 (18179186 / 1000000) (703167567 / 1000000)
    (by unfold Plan; decide) (by norm_num [Price])

private theorem row34 : Eighth.Stage 34 992 :=
  advance row33 45 8 13 (19849216 / 1000000) (857695913 / 1000000)
    (by unfold Plan; decide) (by norm_num [Price])

private theorem row35 : Eighth.Stage 35 1041 :=
  advance row34 49 8 14 (21672663 / 1000000) (1046183463 / 1000000)
    (by unfold Plan; decide) (by norm_num [Price])

private theorem row36 : Eighth.Stage 36 1090 :=
  advance row35 49 8 14 (23663620 / 1000000) (1276093101 / 1000000)
    (by unfold Plan; decide) (by norm_num [Price])

private theorem row37 : Eighth.Stage 37 1139 :=
  advance row36 49 8 14 (25837477 / 1000000) (1556527760 / 1000000)
    (by unfold Plan; decide) (by norm_num [Price])

private theorem row38 : Eighth.Stage 38 1192 :=
  advance row37 53 8 15 (28211036 / 1000000) (1898590837 / 1000000)
    (by unfold Plan; decide) (by norm_num [Price])

private theorem row39 : Eighth.Stage 39 1245 :=
  advance row38 53 8 15 (30802641 / 1000000) (2315825813 / 1000000)
    (by unfold Plan; decide) (by norm_num [Price])

private theorem row40 : Eighth.Stage 40 1298 :=
  advance row39 53 8 15 (33632323 / 1000000) (2824752492 / 1000000)
    (by unfold Plan; decide) (by norm_num [Price])

private theorem row41 : Eighth.Stage 41 1355 :=
  advance row40 57 9 16 (36721954 / 1000000) (3445521072 / 1000000)
    (by unfold Plan; decide) (by norm_num [Price])

private theorem row42 : Eighth.Stage 42 1412 :=
  advance row41 57 9 16 (40095414 / 1000000) (4202709970 / 1000000)
    (by unfold Plan; decide) (by norm_num [Price])

private theorem row43 : Eighth.Stage 43 1469 :=
  advance row42 57 9 16 (43778777 / 1000000) (5126298961 / 1000000)
    (by unfold Plan; decide) (by norm_num [Price])

private theorem row44 : Eighth.Stage 44 1526 :=
  advance row43 57 9 16 (47800512 / 1000000) (6252856188 / 1000000)
    (by unfold Plan; decide) (by norm_num [Price])

private theorem row45 : Eighth.Stage 45 1587 :=
  advance row44 61 9 17 (52191703 / 1000000) (7626986018 / 1000000)
    (by unfold Plan; decide) (by norm_num [Price])

private theorem row46 : Eighth.Stage 46 1648 :=
  advance row45 61 9 17 (56986290 / 1000000) (9303095094 / 1000000)
    (by unfold Plan; decide) (by norm_num [Price])

private theorem row47 : Eighth.Stage 47 1709 :=
  advance row46 61 9 17 (62221332 / 1000000) (11347546478 / 1000000)
    (by unfold Plan; decide) (by norm_num [Price])

private theorem row48 : Eighth.Stage 48 1774 :=
  advance row47 65 10 18 (67937291 / 1000000) (13841287203 / 1000000)
    (by unfold Plan; decide) (by norm_num [Price])

private theorem row49 : Eighth.Stage 49 1839 :=
  advance row48 65 10 18 (74178346 / 1000000) (16883053248 / 1000000)
    (by unfold Plan; decide) (by norm_num [Price])

private theorem row50 : Eighth.Stage 50 1904 :=
  advance row49 65 10 18 (80992735 / 1000000) (20593278849 / 1000000)
    (by unfold Plan; decide) (by norm_num [Price])

private theorem row51 : Eighth.Stage 51 1973 :=
  advance row50 69 10 19 (88433128 / 1000000) (25118864905 / 1000000)
    (by unfold Plan; decide) (by norm_num [Price])

private theorem row52 : Eighth.Stage 52 2042 :=
  advance row51 69 10 19 (96557032 / 1000000) (30638995314 / 1000000)
    (by unfold Plan; decide) (by norm_num [Price])

private theorem row53 : Eighth.Stage 53 2111 :=
  advance row52 69 10 19 (105427238 / 1000000) (37372231484 / 1000000)
    (by unfold Plan; decide) (by norm_num [Price])

private theorem row54 : Eighth.Stage 54 2180 :=
  advance row53 69 10 19 (115112305 / 1000000) (45585165955 / 1000000)
    (by unfold Plan; decide) (by norm_num [Price])

private theorem row55 : Eighth.Stage 55 2253 :=
  advance row54 73 10 20 (125687090 / 1000000) (55602977736 / 1000000)
    (by unfold Plan; decide) (by norm_num [Price])

private theorem row56 : Eighth.Stage 56 2326 :=
  advance row55 73 11 20 (137233327 / 1000000) (67822307286 / 1000000)
    (by unfold Plan; decide) (by norm_num [Price])

private theorem row57 : Eighth.Stage 57 2399 :=
  advance row56 73 11 20 (149840258 / 1000000) (82726960910 / 1000000)
    (by unfold Plan; decide) (by norm_num [Price])

private theorem row58 : Eighth.Stage 58 2476 :=
  advance row57 77 11 21 (163605324 / 1000000) (100907066352 / 1000000)
    (by unfold Plan; decide) (by norm_num [Price])

private theorem row59 : Eighth.Stage 59 2553 :=
  advance row58 77 11 21 (178634917 / 1000000) (123082438031 / 1000000)
    (by unfold Plan; decide) (by norm_num [Price])

private theorem row60 : Eighth.Stage 60 2630 :=
  advance row59 77 11 21 (195045203 / 1000000) (150131077033 / 1000000)
    (by unfold Plan; decide) (by norm_num [Price])

private theorem row61 : Eighth.Stage 61 2711 :=
  advance row60 81 11 22 (212963019 / 1000000) (183123934265 / 1000000)
    (by unfold Plan; decide) (by norm_num [Price])

private theorem row62 : Eighth.Stage 62 2792 :=
  advance row61 81 11 22 (232526854 / 1000000) (223367313173 / 1000000)
    (by unfold Plan; decide) (by norm_num [Price])

private theorem row63 : Eighth.Stage 63 2873 :=
  advance row62 81 12 22 (253887920 / 1000000) (272454590899 / 1000000)
    (by unfold Plan; decide) (by norm_num [Price])

private theorem row64 : Eighth.Stage 64 2954 :=
  advance row63 81 12 22 (277211318 / 1000000) (332329305698 / 1000000)
    (by unfold Plan; decide) (by norm_num [Price])

theorem order8 : Staged.Bound 8 370 := Eighth.finish row64 (by decide)

#print axioms order8
end CollatzDeltaOne.Positive.Windows.Adaptive
end
