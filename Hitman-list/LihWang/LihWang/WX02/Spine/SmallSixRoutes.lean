import LihWang.WX02.Spine.SmallReduction

/-! Order six. Every lookup is checked against the supplied word. -/
noncomputable section
namespace LihWang.WX02.SmallReplay.Six

set_option maxHeartbeats 60000000
set_option maxRecDepth 131072

private def routeCodePart0 (k : ℕ) : ℕ :=
  (if k < 588 then (if k < 27 then (if k < 11 then (if k < 6 then (if k < 4 then (if k < 3 then 0 else 1) else (if k < 5 then 2 else 3)) else (if k < 9 then (if k < 7 then 4 else 5) else (if k < 10 then 60 else 62))) else (if k < 18 then (if k < 13 then (if k < 12 then 66 else 76) else (if k < 14 then 94 else 187)) else (if k < 20 then (if k < 19 then 6 else 7) else (if k < 21 then 8 else 9)))) else (if k < 83 then (if k < 75 then (if k < 73 then (if k < 28 then 14 else 15) else (if k < 74 then 63 else 67)) else (if k < 77 then (if k < 76 then 50331725 else 50331743) else (if k < 82 then 50331840 else 78))) else (if k < 147 then (if k < 91 then (if k < 84 then 96 else 193) else (if k < 146 then 194 else 25)) else (if k < 586 then (if k < 585 then 50331674 else 68) else (if k < 587 then 12582991 else 12583009))))) else (if k < 262153 then (if k < 37449 then (if k < 4681 then (if k < 595 then (if k < 594 then 12583263 else 12583010) else (if k < 658 then 12583228 else 50331965)) else (if k < 4683 then (if k < 4682 then 80 else 180355171) else (if k < 4690 then 180355676 else 4194656))) else (if k < 262148 then (if k < 262146 then (if k < 262145 then 100 else 1084) else (if k < 262147 then 1086 else 1090)) else (if k < 262150 then (if k < 262149 then 1100 else 1118) else (if k < 262152 then 1211 else 245821)))) else (if k < 262164 then (if k < 262157 then (if k < 262155 then (if k < 262154 then 147 else 150) else (if k < 262156 then 153 else 175)) else (if k < 262162 then (if k < 262161 then 200 else 70) else (if k < 262163 then 154 else 179))) else (if k < 262217 then (if k < 262171 then (if k < 262170 then 201 else 117) else (if k < 262216 then 202 else 64)) else (if k < 262219 then (if k < 262218 then 50331800 else 50331803) else (if k < 262220 then 180 else 50331851))))))

private def routeCodePart1 (k : ℕ) : ℕ :=
  (if k < 524360 then (if k < 266833 then (if k < 262730 then (if k < 262289 then (if k < 262227 then (if k < 262226 then 157 else 188) else (if k < 262234 then 204 else 210)) else (if k < 262728 then (if k < 262290 then 131 else 211) else (if k < 262729 then 69 else 387))) else (if k < 262801 then (if k < 262737 then (if k < 262731 then 429 else 423) else (if k < 262738 then 303 else 318)) else (if k < 266825 then (if k < 266824 then 320 else 81) else (if k < 266826 then 180355678 else 180355679)))) else (if k < 524299 then (if k < 524292 then (if k < 524290 then (if k < 299592 then 424 else 101) else (if k < 524291 then 251659270 else 1031)) else (if k < 524297 then (if k < 524293 then 1032 else 1033) else (if k < 524298 then 1094 else 1178))) else (if k < 524306 then (if k < 524304 then (if k < 524300 then 1203 else 1225) else (if k < 524305 then 245770 else 251658260)) else (if k < 524313 then (if k < 524307 then 27 else 28) else (if k < 524314 then 251658261 else 251658271))))) else (if k < 528968 then (if k < 524432 then (if k < 524368 then (if k < 524362 then (if k < 524361 then 50577480 else 50331806) else (if k < 524363 then 189 else 50331865)) else (if k < 524370 then (if k < 524369 then 164 else 195) else (if k < 524377 then 218 else 220))) else (if k < 524874 then (if k < 524872 then (if k < 524433 then 503316512 else 553648175) else (if k < 524873 then 113246514 else 113246641)) else (if k < 524881 then (if k < 524880 then 12583339 else 305) else (if k < 524944 then 336 else 323)))) else (if k < 786450 then (if k < 786436 then (if k < 528976 then (if k < 528969 then 180355681 else 180355664) else (if k < 786435 then 448 else 251659278)) else (if k < 786443 then (if k < 786442 then 1039 else 1141) else (if k < 786449 then 1226 else 251659285))) else (if k < 786506 then (if k < 786457 then (if k < 786456 then 251659295 else 245783) else (if k < 786505 then 251658278 else 50577526)) else (if k < 786513 then (if k < 786512 then 50331869 else 245885) else (if k < 786520 then 222 else 246))))))

private def routeCodePart2 (k : ℕ) : ℕ :=
  (if k < 2097738 then (if k < 2097172 then (if k < 2097156 then (if k < 791112 then (if k < 787017 then (if k < 787016 then 245801 else 245886) else (if k < 787024 then 450 else 341)) else (if k < 2097154 then (if k < 2097153 then 180355686 else 61) else (if k < 2097155 then 148 else 149))) else (if k < 2097163 then (if k < 2097158 then (if k < 2097157 then 160 else 176) else (if k < 2097162 then 226 else 251658310)) else (if k < 2097165 then (if k < 2097164 then 82 else 102) else (if k < 2097171 then 214 else 251658357)))) else (if k < 2097228 then (if k < 2097220 then (if k < 2097218 then (if k < 2097217 then 209 else 251658304) else (if k < 2097219 then 151 else 161)) else (if k < 2097226 then (if k < 2097221 then 177 else 227) else (if k < 2097227 then 251658397 else 181))) else (if k < 2097729 then (if k < 2097290 then (if k < 2097235 then 215 else 251658450) else (if k < 2097291 then 251658371 else 216)) else (if k < 2097731 then (if k < 2097730 then 251658309 else 301) else (if k < 2097732 then 353 else 383))))) else (if k < 2359314 then (if k < 2359298 then (if k < 2101826 then (if k < 2097802 then (if k < 2097739 then 264241455 else 355) else (if k < 2101825 then 251658560 else 251658321)) else (if k < 2101834 then (if k < 2101827 then 608 else 613) else (if k < 2134593 then 251658664 else 251658341))) else (if k < 2359305 then (if k < 2359300 then (if k < 2359299 then 251659334 else 1106) else (if k < 2359301 then 1126 else 1238)) else (if k < 2359307 then (if k < 2359306 then 245776 else 17) else (if k < 2359308 then 18 else 19)))) else (if k < 2359371 then (if k < 2359363 then (if k < 2359361 then (if k < 2359315 then 251658269 else 30) else (if k < 2359362 then 50331719 else 83)) else (if k < 2359369 then (if k < 2359364 then 103 else 230) else (if k < 2359370 then 84 else 104))) else (if k < 2359872 then (if k < 2359433 then (if k < 2359378 then 231 else 234) else (if k < 2359434 then 301989922 else 50331694)) else (if k < 2359874 then (if k < 2359873 then 100909129 else 12582998) else (if k < 2359875 then 106 else 425))))))

private def routeCodePart3 (k : ℕ) : ℕ :=
  (if k < 4194309 then (if k < 2621513 then (if k < 2621443 then (if k < 2363969 then (if k < 2359945 then (if k < 2359882 then 12583019 else 12583308) else (if k < 2363968 then 337 else 89)) else (if k < 2363977 then (if k < 2363970 then 29360238 else 590) else (if k < 2396736 then 4194732 else 115))) else (if k < 2621457 then (if k < 2621450 then (if k < 2621444 then 251659381 else 1233) else (if k < 2621451 then 251659293 else 1054)) else (if k < 2621506 then (if k < 2621458 then 245796 else 48) else (if k < 2621507 then 245950 else 233)))) else (if k < 2622025 then (if k < 2621577 then (if k < 2621521 then (if k < 2621514 then 245879 else 235) else (if k < 2621576 then 236 else 245799)) else (if k < 2622018 then (if k < 2622017 then 301989940 else 100909176) else (if k < 2622024 then 12583356 else 251904123))) else (if k < 2626120 then (if k < 2626112 then (if k < 2622088 then 12583310 else 340) else (if k < 2626113 then 180600959 else 602)) else (if k < 4194307 then (if k < 4194306 then 451 else 251904010) else (if k < 4194308 then 11 else 12))))) else (if k < 4456459 then (if k < 4194435 then (if k < 4194371 then (if k < 4194316 then (if k < 4194315 then 13 else 21) else (if k < 4194370 then 22 else 251658404)) else (if k < 4194379 then (if k < 4194372 then 183 else 240) else (if k < 4194434 then 251658460 else 50331680))) else (if k < 4198978 then (if k < 4194883 then (if k < 4194882 then 50331681 else 264241457) else (if k < 4194946 then 357 else 251658563)) else (if k < 4456452 then (if k < 4456451 then 251658688 else 1045) else (if k < 4456458 then 1046 else 251904036)))) else (if k < 4457089 then (if k < 4456577 then (if k < 4456515 then (if k < 4456514 then 37 else 122) else (if k < 4456522 then 244 else 251658476)) else (if k < 4457025 then (if k < 4456578 then 301989927 else 50331697) else (if k < 4457026 then 245883 else 12583279))) else (if k < 6291523 then (if k < 6291459 then (if k < 4461121 then 251658580 else 251658691) else (if k < 6291460 then 251904023 else 24)) else (if k < 16777226 then (if k < 16777225 then 251658486 else 301989952) else (if k < 16777227 then 50331799 else 50331809))))))

private def routeCodePart4 (k : ℕ) : ℕ :=
  (if k < 17039889 then (if k < 16781834 then (if k < 16777737 then (if k < 16777236 then (if k < 16777234 then (if k < 16777229 then 50331825 else 50331875) else (if k < 16777235 then 162 else 182)) else (if k < 16777298 then (if k < 16777243 then 228 else 229) else (if k < 16777299 then 301990019 else 50331864))) else (if k < 16777746 then (if k < 16777739 then (if k < 16777738 then 855638085 else 50331949) else (if k < 16777740 then 50332001 else 50332031)) else (if k < 16777810 then (if k < 16777747 then 304 else 319) else (if k < 16781833 then 301990208 else 1161822289)))) else (if k < 17039379 then (if k < 17039371 then (if k < 17039369 then (if k < 16781842 then 155189856 else 384) else (if k < 17039370 then 71 else 50331731)) else (if k < 17039377 then (if k < 17039372 then 50331751 else 50331878) else (if k < 17039378 then 85 else 105))) else (if k < 17039880 then (if k < 17039441 then (if k < 17039386 then 232 else 238) else (if k < 17039442 then 251658274 else 46)) else (if k < 17039882 then (if k < 17039881 then 616562761 else 50331734) else (if k < 17039883 then 50331754 else 50332073))))) else (if k < 17302033 then (if k < 17301521 then (if k < 17043977 then (if k < 17039953 then (if k < 17039890 then 109 else 322) else (if k < 17043976 then 50331985 else 406847577)) else (if k < 17301514 then (if k < 17043985 then 155189358 else 426) else (if k < 17301515 then 190 else 50331881))) else (if k < 17301585 then (if k < 17301529 then (if k < 17301522 then 245882 else 239) else (if k < 17301584 then 243 else 503316519)) else (if k < 17302026 then (if k < 17302025 then 251658292 else 12828792) else (if k < 17302032 then 50332092 else 12828979)))) else (if k < 18874378 then (if k < 18874370 then (if k < 17306120 then (if k < 17302096 then 338 else 50331988) else (if k < 17306128 then 130269311 else 449)) else (if k < 18874372 then (if k < 18874371 then 72 else 87) else (if k < 18874373 then 50331759 else 248))) else (if k < 18874442 then (if k < 18874380 then (if k < 18874379 then 251658325 else 108) else (if k < 18874387 then 242 else 251658478)) else (if k < 18874881 then (if k < 18874443 then 34 else 35) else (if k < 18874882 then 868221001 else 88))))))

private def routeCodePart5 (k : ℕ) : ℕ :=
  (if k < 20972035 then (if k < 19136586 then (if k < 18878986 then (if k < 18874954 then (if k < 18874890 then (if k < 18874884 then 112 else 385) else (if k < 18874891 then 251658349 else 356)) else (if k < 18878978 then (if k < 18878977 then 553648465 else 1061159001) else (if k < 18878979 then 114 else 631))) else (if k < 19136522 then (if k < 19136515 then (if k < 18911745 then 251658666 else 503316595) else (if k < 19136516 then 118 else 50331871)) else (if k < 19136530 then (if k < 19136523 then 119 else 241) else (if k < 19136585 then 245 else 245810)))) else (if k < 19141129 then (if k < 19137034 then (if k < 19137027 then (if k < 19137026 then 50331699 else 120) else (if k < 19137033 then 442 else 245881)) else (if k < 19141121 then (if k < 19137097 then 397 else 50332056) else (if k < 19141122 then 62914684 else 54526552))) else (if k < 20971531 then (if k < 20971523 then (if k < 19173888 then 4194749 else 188989568) else (if k < 20971524 then 125 else 247)) else (if k < 20971587 then (if k < 20971586 then 251658483 else 50331687) else (if k < 20972034 then 50331688 else 307))))) else (if k < 134217810 then (if k < 33817105 then (if k < 33554451 then (if k < 20976130 then (if k < 20972098 then 359 else 503316820) else (if k < 33554450 then 251658689 else 32)) else (if k < 33816593 then (if k < 33554962 then 33 else 301990211) else (if k < 33816594 then 251658279 else 49))) else (if k < 134217801 then (if k < 35651595 then (if k < 35651594 then 301990228 else 39) else (if k < 35652106 then 40 else 553648468)) else (if k < 134217803 then (if k < 134217802 then 868220997 else 62914861) else (if k < 134217804 then 62914913 else 62914943)))) else (if k < 134479946 then (if k < 134221898 then (if k < 134217874 then (if k < 134217811 then 264241456 else 12583231) else (if k < 134221897 then 321 else 1182793809)) else (if k < 134479944 then (if k < 134221906 then 176161376 else 12583296) else (if k < 134479945 then 603979849 else 62914646))) else (if k < 134480017 then (if k < 134479953 then (if k < 134479947 then 62914666 else 62914985) else (if k < 134479954 then 12583021 else 12583234)) else (if k < 134484041 then (if k < 134484040 then 325 else 427819097) else (if k < 134484049 then 176160878 else 12583338))))))

private def routeCodePart6 (k : ℕ) : ℕ :=
  (if k < 150994963 then (if k < 136319050 then (if k < 136314946 then (if k < 134742160 then (if k < 134742096 then (if k < 134742090 then 245880 else 62915004) else (if k < 134742097 then 264241459 else 12583250)) else (if k < 134746192 then (if k < 134746184 then 327 else 117686399) else (if k < 136314945 then 12583361 else 855638089))) else (if k < 136314955 then (if k < 136314948 then (if k < 136314947 then 62914648 else 62914672) else (if k < 136314954 then 12583297 else 264241261)) else (if k < 136319041 then (if k < 136315018 then 12583268 else 251658565) else (if k < 136319042 then 1082130521 else 75497586)))) else (if k < 138412099 then (if k < 136577098 then (if k < 136577091 then (if k < 136577090 then 264241578 else 62914680) else (if k < 136577097 then 12583354 else 12828793)) else (if k < 136581193 then (if k < 136577161 then 12583309 else 339) else (if k < 138412098 then 12583357 else 251904307))) else (if k < 150994954 then (if k < 138416194 then (if k < 138412162 then 12583271 else 251658567) else (if k < 150994953 then 264241601 else 767557705)) else (if k < 150994956 then (if k < 150994955 then 113246296 else 113246320) else (if k < 150994962 then 113246593 else 12583025))))) else (if k < 153092170 then (if k < 151257106 then (if k < 150999058 then (if k < 150999049 then (if k < 150995026 then 12583236 else 301990213) else (if k < 150999050 then 603979865 else 163577970)) else (if k < 151257099 then (if k < 151257098 then 386 else 113246328) else (if k < 151257105 then 100663738 else 12583035))) else (if k < 153092099 then (if k < 151261194 then (if k < 151257169 then 12583238 else 50331987) else (if k < 151261201 then 100663896 else 443)) else (if k < 153092106 then (if k < 153092100 then 113246334 else 12583364) else (if k < 153092107 then 264241275 else 12583270)))) else (if k < 1073742418 then (if k < 167772178 then (if k < 153096195 then (if k < 153096194 then 553648467 else 127) else (if k < 153096202 then 113246840 else 251658683)) else (if k < 1073742410 then (if k < 1073742409 then 301990215 else 1186988113) else (if k < 1073742411 then 180355680 else 180355685))) else (if k < 1074004561 then (if k < 1074004553 then (if k < 1074004552 then 16777600 else 432013401) else (if k < 1074004554 then 180355182 else 180355662)) else (if k < 1074266697 then (if k < 1074266696 then 16777642 else 113492095) else (if k < 1074266704 then 180355674 else 16777665))))))

private def routeCodePart7 (k : ℕ) : ℕ :=
  (if k < 68719738891 then (if k < 1207959634 then (if k < 1090519562 then (if k < 1076101698 then (if k < 1075839562 then (if k < 1075839554 then 520093785 else 79691890) else (if k < 1076101697 then 268435882 else 180600956)) else (if k < 1077936706 then (if k < 1076101705 then 16777816 else 16777661) else (if k < 1090519561 then 268435905 else 1174405209))) else (if k < 1092616714 then (if k < 1090781705 then (if k < 1090519570 then 167772274 else 4194690) else (if k < 1090781713 then 130269308 else 4194747)) else (if k < 1207959626 then (if k < 1207959625 then 255852987 else 1186988121) else (if k < 1207959627 then 180355186 else 180355703)))) else (if k < 68719738881 then (if k < 1210056770 then (if k < 1208221770 then (if k < 1208221769 then 29360514 else 117686396) else (if k < 1208221777 then 180355672 else 25166267)) else (if k < 1224736778 then (if k < 1210056778 then 130023551 else 276824507) else (if k < 1224736786 then 180355199 else 4194757))) else (if k < 68719738885 then (if k < 68719738883 then (if k < 68719738882 then 1087 else 1091) else (if k < 68719738884 then 1101 else 1119)) else (if k < 68719738889 then (if k < 68719738888 then 1216 else 50332736) else (if k < 68719738890 then 1176 else 50332827))))) else (if k < 68719739024 then (if k < 68719738952 then (if k < 68719738898 then (if k < 68719738896 then (if k < 68719738892 then 50332852 else 50332875) else (if k < 68719738897 then 246856 else 1182)) else (if k < 68719738905 then (if k < 68719738899 then 50332861 else 1241) else (if k < 68719738906 then 50578550 else 1245))) else (if k < 68719738960 then (if k < 68719738954 then (if k < 68719738953 then 163 else 49319) else (if k < 68719738955 then 50380996 else 50381049)) else (if k < 68719738962 then (if k < 68719738961 then 166 else 198) else (if k < 68719738969 then 49410 else 256)))) else (if k < 68719743560 then (if k < 68719739466 then (if k < 68719739464 then (if k < 68719739025 then 132 else 49424) else (if k < 68719739465 then 395 else 499)) else (if k < 68719739473 then (if k < 68719739472 then 477 else 311) else (if k < 68719739536 then 342 else 330))) else (if k < 68720001027 then (if k < 68719743568 then (if k < 68719743561 then 180404834 else 180404835) else (if k < 68720001026 then 492 else 1102)) else (if k < 68720001033 then (if k < 68720001028 then 1120 else 1217) else (if k < 68720001034 then 1181 else 1212))))))

private def routeCodePart8 (k : ℕ) : ℕ :=
  (if k < 68721573900 then (if k < 68720005704 then (if k < 68720001098 then (if k < 68720001048 then (if k < 68720001041 then (if k < 68720001040 then 1228 else 1188) else (if k < 68720001042 then 1219 else 1242)) else (if k < 68720001096 then (if k < 68720001049 then 246909 else 1246) else (if k < 68720001097 then 50342 else 50374))) else (if k < 68720001168 then (if k < 68720001105 then (if k < 68720001104 then 1282 else 237) else (if k < 68720001112 then 273 else 257)) else (if k < 68720001609 then (if k < 68720001608 then 288 else 439) else (if k < 68720001616 then 481 else 350)))) else (if k < 68721573889 then (if k < 68720263192 then (if k < 68720263178 then (if k < 68720263171 then 623 else 1218) else (if k < 68720263185 then 1234 else 1244)) else (if k < 68720263248 then (if k < 68720263241 then 1270 else 50432) else (if k < 68720263752 then 1281 else 246254))) else (if k < 68721573893 then (if k < 68721573891 then (if k < 68721573890 then 251659328 else 1175) else (if k < 68721573892 then 1185 else 1201)) else (if k < 68721573898 then (if k < 68721573897 then 1251 else 50332743) else (if k < 68721573899 then 1107 else 1127))))) else (if k < 68721574466 then (if k < 68721573961 then (if k < 68721573953 then (if k < 68721573907 then (if k < 68721573906 then 1254 else 50332862) else (if k < 68721573952 then 1257 else 503562305)) else (if k < 68721573955 then (if k < 68721573954 then 49308 else 49317) else (if k < 68721573956 then 49336 else 49402))) else (if k < 68721574025 then (if k < 68721573963 then (if k < 68721573962 then 50332840 else 1221) else (if k < 68721573970 then 1275 else 50332931)) else (if k < 68721574464 then (if k < 68721574026 then 49351 else 49412) else (if k < 68721574465 then 49226 else 49540)))) else (if k < 68721578569 then (if k < 68721574537 then (if k < 68721574473 then (if k < 68721574467 then 49582 else 49608) else (if k < 68721574474 then 49543 else 49551)) else (if k < 68721578561 then (if k < 68721578560 then 49495 else 49242) else (if k < 68721578562 then 49764 else 49767))) else (if k < 68721836036 then (if k < 68721836034 then (if k < 68721611328 then 49630 else 49268) else (if k < 68721836035 then 251659421 else 1205)) else (if k < 68721836042 then (if k < 68721836041 then 1239 else 1108) else (if k < 68721836043 then 1128 else 1255))))))

private def routeCodePart9 (k : ℕ) : ℕ :=
  (if k < 68723671044 then (if k < 68721836680 then (if k < 68721836113 then (if k < 68721836099 then (if k < 68721836097 then (if k < 68721836050 then 246903 else 1259) else (if k < 68721836098 then 50331816 else 197)) else (if k < 68721836105 then (if k < 68721836104 then 251 else 245930) else (if k < 68721836106 then 219 else 261))) else (if k < 68721836609 then (if k < 68721836169 then (if k < 68721836168 then 267 else 133) else (if k < 68721836608 then 277 else 113492358)) else (if k < 68721836616 then (if k < 68721836610 then 500 else 479) else (if k < 68721836617 then 393 else 409)))) else (if k < 68722098249 then (if k < 68722098179 then (if k < 68721840705 then (if k < 68721840704 then 349 else 617) else (if k < 68721840712 then 618 else 493)) else (if k < 68722098193 then (if k < 68722098186 then 251659474 else 1258) else (if k < 68722098242 then 1260 else 50331907))) else (if k < 68722098760 then (if k < 68722098312 then (if k < 68722098256 then 1291 else 246028) else (if k < 68722098753 then 50577678 else 100909539)) else (if k < 68723671042 then (if k < 68722102848 then 246161 else 151241340) else (if k < 68723671043 then 251659428 else 1207))))) else (if k < 68723933257 then (if k < 68723671170 then (if k < 68723671106 then (if k < 68723671051 then (if k < 68723671050 then 1264 else 1146) else (if k < 68723671105 then 1268 else 171)) else (if k < 68723671114 then (if k < 68723671107 then 208 else 253) else (if k < 68723671169 then 262 else 139))) else (if k < 68723675713 then (if k < 68723671618 then (if k < 68723671617 then 269 else 368) else (if k < 68723671681 then 436 else 346)) else (if k < 68723933194 then (if k < 68723933187 then 482 else 251659484) else (if k < 68723933250 then 251659500 else 1286)))) else (if k < 68736253961 then (if k < 68723937856 then (if k < 68723933761 then (if k < 68723933313 then 246040 else 50331931) else (if k < 68723933824 then 246129 else 50577785)) else (if k < 68725768258 then (if k < 68725768195 then 246255 else 251659510) else (if k < 68736253960 then 271 else 294977))) else (if k < 68736253969 then (if k < 68736253963 then (if k < 68736253962 then 50380956 else 50380965) else (if k < 68736253964 then 50380984 else 50381050)) else (if k < 68736253971 then (if k < 68736253970 then 246953 else 1215) else (if k < 68736253978 then 1276 else 247047))))))

private def routeCodePart10 (k : ℕ) : ℕ :=
  (if k < 68736778320 then (if k < 68736516113 then (if k < 68736254545 then (if k < 68736254474 then (if k < 68736254472 then (if k < 68736254034 then 50380999 else 50381060) else (if k < 68736254473 then 100712522 else 50381188)) else (if k < 68736254481 then (if k < 68736254475 then 50381230 else 50381256) else (if k < 68736254482 then 49460 else 49480))) else (if k < 68736516105 then (if k < 68736258569 then (if k < 68736258568 then 50381143 else 155238490) else (if k < 68736258577 then 155239012 else 49609)) else (if k < 68736516107 then (if k < 68736516106 then 168 else 50331845) else (if k < 68736516112 then 50331899 else 245931)))) else (if k < 68736516624 then (if k < 68736516177 then (if k < 68736516121 then (if k < 68736516114 then 212 else 264) else (if k < 68736516176 then 276 else 50331781)) else (if k < 68736516617 then (if k < 68736516616 then 50331925 else 63160710) else (if k < 68736516618 then 50332148 else 50332127))) else (if k < 68736520720 then (if k < 68736516688 then (if k < 68736516625 then 314 else 344) else (if k < 68736520712 then 50331997 else 155189865)) else (if k < 68736778257 then (if k < 68736778250 then 488 else 259) else (if k < 68736778264 then 251659526 else 246031))))) else (if k < 68738351626 then (if k < 68738351115 then (if k < 68738351107 then (if k < 68736778768 then (if k < 68736778761 then 246030 else 12829155) else (if k < 68738351106 then 12829050 else 251708582)) else (if k < 68738351113 then (if k < 68738351108 then 186 else 50331902) else (if k < 68738351114 then 170 else 207))) else (if k < 68738351617 then (if k < 68738351177 then (if k < 68738351122 then 255 else 265) else (if k < 68738351178 then 135 else 266)) else (if k < 68738351619 then (if k < 68738351618 then 390 else 432) else (if k < 68738351625 then 470 else 392)))) else (if k < 68738613258 then (if k < 68738355714 then (if k < 68738355712 then (if k < 68738351689 then 400 else 410) else (if k < 68738355713 then 117440603 else 619)) else (if k < 68738388480 then (if k < 68738355721 then 633 else 480) else (if k < 68738613251 then 129 else 251708672))) else (if k < 68738613769 then (if k < 68738613321 then (if k < 68738613265 then 251659531 else 280) else (if k < 68738613762 then 50331934 else 483)) else (if k < 68738617857 then (if k < 68738613832 then 12583323 else 50577820) else (if k < 68738617864 then 62915195 else 25412071))))))

private def routeCodePart11 (k : ℕ) : ℕ :=
  (if k < 68854218832 then (if k < 68853694539 then (if k < 68753031697 then (if k < 68740448833 then (if k < 68740448322 then (if k < 68740448266 then 251659521 else 268) else (if k < 68740448770 then 270 else 378)) else (if k < 68753031185 then (if k < 68740452865 then 371 else 484) else (if k < 68753031186 then 50331787 else 50331917))) else (if k < 68755128841 then (if k < 68753293840 then (if k < 68753293329 then 50331994 else 283) else (if k < 68755128330 then 246137 else 50331918)) else (if k < 68853694537 then (if k < 68853694536 then 50332019 else 113295434) else (if k < 68853694538 then 62964100 else 62964142)))) else (if k < 68853956681 then (if k < 68853698632 then (if k < 68853694546 then (if k < 68853694545 then 62964168 else 12632372) else (if k < 68853694609 then 12632392 else 49484)) else (if k < 68853698641 then (if k < 68853698633 then 176210010 else 176210532) else (if k < 68853956680 then 12632521 else 50577798))) else (if k < 68853956752 then (if k < 68853956688 then (if k < 68853956682 then 62915060 else 62915039) else (if k < 68853956689 then 12583226 else 12583256)) else (if k < 68853960784 then (if k < 68853960776 then 334 else 176161385) else (if k < 68854218825 then 12583400 else 246243))))) else (if k < 68870471690 then (if k < 68855795785 then (if k < 68855791689 then (if k < 68855791682 then (if k < 68855791681 then 246138 else 62914950) else (if k < 68855791683 then 62914992 else 12583382)) else (if k < 68855791753 then (if k < 68855791690 then 12583304 else 12583312) else (if k < 68855795777 then 345 else 75498091))) else (if k < 68857888834 then (if k < 68856053896 then (if k < 68856053833 then 12583392 else 411) else (if k < 68856057928 then 50577779 else 4440551)) else (if k < 68857892929 then (if k < 68857888897 then 12583290 else 377) else (if k < 68870471689 then 12583396 else 113246598)))) else (if k < 68870733834 then (if k < 68870471761 then (if k < 68870471697 then (if k < 68870471691 then 113246640 else 113246678) else (if k < 68870471698 then 310 else 329)) else (if k < 68870475785 then (if k < 68870475784 then 50331993 else 91) else (if k < 68870475793 then 163578475 else 471))) else (if k < 68870737936 then (if k < 68870733904 then (if k < 68870733841 then 100663779 else 369) else (if k < 68870737929 then 246131 else 635)) else (if k < 68872568842 then (if k < 68872568835 then 17023460 else 494) else (if k < 68872568905 then 401 else 412))))))

private def routeCodePart12 (k : ℕ) : ℕ :=
  (if k < 137439477777 then (if k < 69809996296 then (if k < 69793481289 then (if k < 69793219145 then (if k < 68887248913 then (if k < 68872572937 then 636 else 487) else (if k < 69793219144 then 50332025 else 180404314)) else (if k < 69793219153 then (if k < 69793219146 then 180404836 else 180404839) else (if k < 69793481288 then 16826825 else 180355689))) else (if k < 69795316289 then (if k < 69793743432 then (if k < 69793481296 then 180355690 else 16777704) else (if k < 69795316288 then 113492604 else 180600923)) else (if k < 69795578440 then (if k < 69795316297 then 79692395 else 16777696) else (if k < 69797413441 then 246247 else 16777700)))) else (if k < 69927698512 then (if k < 69927436361 then (if k < 69809996305 then (if k < 69809996297 then 130269275 else 167772779) else (if k < 69927436360 then 4194775 else 117686363)) else (if k < 69927436369 then (if k < 69927436362 then 180355691 else 180355705) else (if k < 69927698505 then 29360599 else 117686907))) else (if k < 137439477763 then (if k < 69944213521 then (if k < 69929533513 then 246244 else 25166311) else (if k < 137439477762 then 495 else 301990937)) else (if k < 137439477770 then (if k < 137439477769 then 50332698 else 1155) else (if k < 137439477776 then 50332883 else 503317536))))) else (if k < 137441312848 then (if k < 137441312777 then (if k < 137439477840 then (if k < 137439477832 then (if k < 137439477784 then 553649199 else 246825) else (if k < 137439477833 then 1156 else 50382096)) else (if k < 137441312770 then (if k < 137439478344 then 1312 else 12632561) else (if k < 137441312771 then 251659395 else 1240))) else (if k < 137441312833 then (if k < 137441312784 then (if k < 137441312778 then 301990946 else 50332718) else (if k < 137441312785 then 553649191 else 301990964)) else (if k < 137441312840 then (if k < 137441312834 then 50375 else 50436) else (if k < 137441312841 then 1157 else 1301)))) else (if k < 137443147785 then (if k < 137441313352 then (if k < 137441313344 then (if k < 137441312904 then 50578702 else 553648186) else (if k < 137441313345 then 113787014 else 49637)) else (if k < 137443147778 then (if k < 137441317440 then 49573 else 49789) else (if k < 137443147779 then 50332704 else 50332705))) else (if k < 137443147849 then (if k < 137443147841 then (if k < 137443147786 then 251905063 else 50332721) else (if k < 137443147842 then 1163 else 1293)) else (if k < 137443147905 then (if k < 137443147904 then 50332955 else 540714) else (if k < 137443148352 then 302039096 else 252149901))))))

private def routeCodePart13 (k : ℕ) : ℕ :=
  (if k < 137575268417 then (if k < 137457827857 then (if k < 137455992912 then (if k < 137455992842 then (if k < 137443152448 then (if k < 137443148416 then 49599 else 251658622) else (if k < 137455992841 then 49654 else 1223)) else (if k < 137455992849 then (if k < 137455992848 then 1284 else 251659403) else (if k < 137455992856 then 1306 else 247069))) else (if k < 137457827842 then (if k < 137455993353 then (if k < 137455993352 then 503316538 else 13123718) else (if k < 137455993360 then 50381285 else 49531)) else (if k < 137457827849 then (if k < 137457827843 then 251708548 else 50470) else (if k < 137457827850 then 251659397 else 1314)))) else (if k < 137457832449 then (if k < 137457828354 then (if k < 137457827913 then (if k < 137457827912 then 247068 else 50872364) else (if k < 137457828353 then 302040121 else 50626694)) else (if k < 137457828361 then (if k < 137457828360 then 49624 else 264241292) else (if k < 137457828424 then 49566 else 301990308))) else (if k < 137472508432 then (if k < 137472507920 then (if k < 137457832456 then 49750 else 251658726) else (if k < 137472507921 then 50872362 else 251707448)) else (if k < 137573433417 then (if k < 137573433416 then 301990270 else 540806) else (if k < 137573433424 then 62964197 else 12632443))))) else (if k < 138646913096 then (if k < 137589948432 then (if k < 137575268488 then (if k < 137575268424 then (if k < 137575268418 then 63209606 else 12632536) else (if k < 137575268425 then 251658380 else 12632478)) else (if k < 137589948425 then (if k < 137575272520 then 251658614 else 264241638) else (if k < 137589948426 then 113541254 else 113295832))) else (if k < 137589952528 then (if k < 137589948496 then (if k < 137589948433 then 251707533 else 49527) else (if k < 137589952520 then 301990262 else 295054)) else (if k < 138514793032 then (if k < 138512958024 then 49625 else 180404861) else (if k < 138529473040 then 268435942 else 4243929)))) else (if k < 549756076041 then (if k < 549756076034 then (if k < 138646913104 then (if k < 138646913097 then 117981326 else 180404822) else (if k < 549756076033 then 25215449 else 301990976)) else (if k < 549756076036 then (if k < 549756076035 then 50332823 else 50332833) else (if k < 549756076037 then 50332849 else 50332899))) else (if k < 549756076050 then (if k < 549756076043 then (if k < 549756076042 then 1095 else 50332755) else (if k < 549756076044 then 50332775 else 50332902)) else (if k < 549756076096 then (if k < 549756076051 then 1214 else 50332905) else (if k < 549756076097 then 50577473 else 156))))))

private def routeCodePart14 (k : ℕ) : ℕ :=
  (if k < 549756338248 then (if k < 549756080704 then (if k < 549756076170 then (if k < 549756076106 then (if k < 549756076100 then (if k < 549756076099 then 165 else 184) else (if k < 549756076105 then 250 else 50578600)) else (if k < 549756076114 then (if k < 549756076107 then 50332869 else 50332923) else (if k < 549756076169 then 50578691 else 199))) else (if k < 549756076611 then (if k < 549756076609 then (if k < 549756076608 then 260 else 74) else (if k < 549756076610 then 388 else 430)) else (if k < 549756076618 then (if k < 549756076617 then 456 else 391) else (if k < 549756076681 then 399 else 343)))) else (if k < 549756338185 then (if k < 549756113472 then (if k < 549756080706 then (if k < 549756080705 then 90 else 612) else (if k < 549756080713 then 615 else 478)) else (if k < 549756338179 then (if k < 549756338178 then 116 else 1186) else (if k < 549756338180 then 1206 else 1252))) else (if k < 549756338194 then (if k < 549756338187 then (if k < 549756338186 then 1109 else 1129) else (if k < 549756338193 then 1256 else 246906)) else (if k < 549756338242 then (if k < 549756338241 then 1263 else 245929) else (if k < 549756338243 then 191 else 252))))) else (if k < 549756600330 then (if k < 549756338754 then (if k < 549756338312 then (if k < 549756338250 then (if k < 549756338249 then 251658411 else 1236) else (if k < 549756338257 then 1288 else 251658502)) else (if k < 549756338752 then (if k < 549756338313 then 251658379 else 282) else (if k < 549756338753 then 12828981 else 434))) else (if k < 549756342848 then (if k < 549756338761 then (if k < 549756338760 then 460 else 251658608) else (if k < 549756338824 then 413 else 251658586)) else (if k < 549756342856 then (if k < 549756342849 then 621 else 622) else (if k < 549756600323 then 251658722 else 1253)))) else (if k < 549757911042 then (if k < 549756600400 then (if k < 549756600386 then (if k < 549756600337 then 1262 else 1267) else (if k < 549756600393 then 246023 else 1300)) else (if k < 549756600897 then (if k < 549756600456 then 251658511 else 246045) else (if k < 549756600904 then 246226 else 246182))) else (if k < 549757911051 then (if k < 549757911044 then (if k < 549757911043 then 1096 else 1111) else (if k < 549757911045 then 1135 else 1272)) else (if k < 549757911106 then (if k < 549757911052 then 1142 else 1247) else (if k < 549757911107 then 251707558 else 50332858))))))

private def routeCodePart15 (k : ℕ) : ℕ :=
  (if k < 549760008196 then (if k < 549758173258 then (if k < 549758173186 then (if k < 549757911618 then (if k < 549757911170 then (if k < 549757911115 then 1278 else 251707648) else (if k < 549757911171 then 251707524 else 294)) else (if k < 549757911682 then (if k < 549757911619 then 264290615 else 363) else (if k < 549757915714 then 251707722 else 251707884))) else (if k < 549758173195 then (if k < 549758173188 then (if k < 549758173187 then 251659349 else 1132) else (if k < 549758173194 then 1266 else 1143)) else (if k < 549758173250 then (if k < 549758173249 then 1265 else 251904170) else (if k < 549758173251 then 1231 else 1279)))) else (if k < 549758435338 then (if k < 549758173762 then (if k < 549758173314 then (if k < 549758173313 then 251658507 else 251658373) else (if k < 549758173761 then 290 else 264241545)) else (if k < 549758177857 then (if k < 549758173825 then 435 else 251658589) else (if k < 549758435331 then 251658733 else 251659502))) else (if k < 549758435905 then (if k < 549758435401 then (if k < 549758435394 then 1269 else 1289) else (if k < 549758435457 then 251904280 else 246044)) else (if k < 549758440000 then (if k < 549758435968 then 246167 else 503562617) else (if k < 549760008195 then 251904495 else 1149))))) else (if k < 549772591618 then (if k < 549772591109 then (if k < 549772591105 then (if k < 549760270339 then (if k < 549760008259 then 1271 else 251658497) else (if k < 549760270402 then 251659507 else 251904268)) else (if k < 549772591107 then (if k < 549772591106 then 49217 else 49311) else (if k < 549772591108 then 49324 else 49330))) else (if k < 549772591123 then (if k < 549772591115 then (if k < 549772591114 then 49447 else 1193) else (if k < 549772591116 then 1209 else 1298)) else (if k < 549772591179 then (if k < 549772591178 then 1287 else 553648327) else (if k < 549772591617 then 49427 else 755023946)))) else (if k < 549772595722 then (if k < 549772591627 then (if k < 549772591620 then (if k < 549772591619 then 49454 else 49506) else (if k < 549772591626 then 49606 else 251707700)) else (if k < 549772595713 then (if k < 549772591690 then 49512 else 553648471) else (if k < 549772595714 then 1010876506 else 49768))) else (if k < 549772853257 then (if k < 549772853251 then (if k < 549772853250 then 251707849 else 169) else (if k < 549772853252 then 185 else 274)) else (if k < 549772853259 then (if k < 549772853258 then 251658410 else 205) else (if k < 549772853266 then 278 else 251658505))))))

private def routeCodePart16 (k : ℕ) : ℕ :=
  (if k < 549774950466 then (if k < 549773115906 then (if k < 549772857856 then (if k < 549772853763 then (if k < 549772853761 then (if k < 549772853322 then 251658375 else 279) else (if k < 549772853762 then 246149 else 431)) else (if k < 549772853770 then (if k < 549772853769 then 458 else 251658632) else (if k < 549772853833 then 404 else 251658650))) else (if k < 549773115395 then (if k < 549772857865 then (if k < 549772857857 then 277069915 else 620) else (if k < 549772890624 then 251658720 else 251658369)) else (if k < 549773115409 then (if k < 549773115402 then 263 else 251659529) else (if k < 549773115465 then 251658508 else 246047)))) else (if k < 549774688322 then (if k < 549774688258 then (if k < 549773115976 then (if k < 549773115913 then 246222 else 12829091) else (if k < 549773120008 then 251658611 else 251658724)) else (if k < 549774688260 then (if k < 549774688259 then 251904171 else 224) else (if k < 549774688267 then 292 else 251658516))) else (if k < 549774688834 then (if k < 549774688770 then (if k < 549774688323 then 503316613 else 291) else (if k < 549774688771 then 251658554 else 365)) else (if k < 549774950403 then (if k < 549774692866 then 503316829 else 251658728) else (if k < 549774950410 then 251659540 else 251658520))))) else (if k < 549890031754 then (if k < 549789630985 then (if k < 549789368330 then (if k < 549774950977 then (if k < 549774950914 then 287 else 419) else (if k < 549776785411 then 251904412 else 251904271)) else (if k < 549789368842 then (if k < 549789368331 then 503316619 else 281) else (if k < 549789630474 then 503316826 else 284))) else (if k < 549890031682 then (if k < 549791465986 then (if k < 549791465475 then 503316851 else 285) else (if k < 549890031681 then 251904377 else 767606858)) else (if k < 549890031690 then (if k < 549890031683 then 12632366 else 12632418) else (if k < 549890031691 then 264290612 else 12632424)))) else (if k < 549890293897 then (if k < 549890293826 then (if k < 549890035786 then (if k < 549890035777 then 251707724 else 1031848026) else (if k < 549890293825 then 264290761 else 389)) else (if k < 549890293833 then (if k < 549890293827 then 12583343 else 12583370) else (if k < 549890293834 then 264241544 else 12583316))) else (if k < 549890556040 then (if k < 549890555970 then (if k < 549890297929 then 251658585 else 264241632) else (if k < 549890555977 then 462 else 246179)) else (if k < 549892128834 then (if k < 549890560072 then 251658617 else 264241636) else (if k < 549892128835 then 264241466 else 12583277))))))

private def routeCodePart17 (k : ℕ) : ℕ :=
  (if k < 550963773506 then (if k < 549907075081 then (if k < 549906808842 then (if k < 549892395073 then (if k < 549892390978 then (if k < 549892132930 then 251658574 else 264241640) else (if k < 549892391041 then 12583331 else 503562611)) else (if k < 549906808835 then (if k < 549906808834 then 256098791 else 309) else (if k < 549906808836 then 361 else 468))) else (if k < 549906812938 then (if k < 549906808906 then (if k < 549906808843 then 264241462 else 362) else (if k < 549906812930 then 503316825 else 634)) else (if k < 549907070986 then (if k < 549907070979 then 251658711 else 466) else (if k < 549907071049 then 407 else 251658652)))) else (if k < 550829818433 then (if k < 550829556289 then (if k < 549908906050 then (if k < 549908905987 then 251658727 else 422) else (if k < 549923586058 then 251904371 else 503316857)) else (if k < 550829556298 then (if k < 550829556290 then 1036042330 else 79692392) else (if k < 550829818432 then 268485065 else 1036238939))) else (if k < 550831915585 then (if k < 550830080584 then (if k < 550829818441 then 29360748 else 268435936) else (if k < 550831653442 then 268435940 else 268435944)) else (if k < 550846333450 then (if k < 550846333441 then 251904487 else 784580699) else (if k < 550963773505 then 255853015 else 771997787))))) else (if k < 618475814992 then (if k < 618475814921 then (if k < 550965870658 then (if k < 550963806273 then (if k < 550963773514 then 29360762 else 281018839) else (if k < 550964035657 then 780140673 else 276824551)) else (if k < 618475814914 then (if k < 558362530305 then 251904484 else 761266305) else (if k < 618475814915 then 301991043 else 50332888))) else (if k < 618475814977 then (if k < 618475814928 then (if k < 618475814922 then 503317538 else 1070) else (if k < 618475814929 then 50578471 else 251659316)) else (if k < 618475814984 then (if k < 618475814978 then 50382023 else 50382084) else (if k < 618475814985 then 50332805 else 50332949)))) else (if k < 618477649930 then (if k < 618475815496 then (if k < 618475815488 then (if k < 618475815048 then 247054 else 553697338) else (if k < 618475815489 then 113737862 else 485)) else (if k < 618477649923 then (if k < 618477649922 then 421 else 1058) else (if k < 618477649929 then 1059 else 301990962))) else (if k < 618477650048 then (if k < 618477649986 then (if k < 618477649985 then 50332723 else 1159) else (if k < 618477649993 then 50332938 else 50332958)) else (if k < 618477650496 then (if k < 618477650049 then 553697324 else 302039097) else (if k < 618477650497 then 252199049 else 12583352))))))

private def routeCodePart18 (k : ℕ) : ℕ :=
  (if k < 618609770569 then (if k < 618492330568 then (if k < 618492329994 then (if k < 618479484994 then (if k < 618479484930 then (if k < 618477654592 then 381 else 4243954) else (if k < 618479484931 then 50332711 else 50332712)) else (if k < 618492329987 then (if k < 618492329986 then 1294 else 503366855) else (if k < 618492329993 then 50451 else 251659399))) else (if k < 618492330497 then (if k < 618492330056 then (if k < 618492330001 then 1303 else 247071) else (if k < 618492330057 then 503365686 else 49211)) else (if k < 618492330504 then (if k < 618492330498 then 541173 else 50332137) else (if k < 618492330505 then 251953288 else 49569)))) else (if k < 618494165506 then (if k < 618494165002 then (if k < 618494164994 then (if k < 618492334600 then 50332066 else 49648) else (if k < 618494164995 then 503317637 else 1315)) else (if k < 618494165058 then (if k < 618494165057 then 1311 else 50380854) else (if k < 618494165505 then 50380855 else 295048))) else (if k < 618508845066 then (if k < 618494169601 then (if k < 618494165569 then 49590 else 251707810) else (if k < 618508845065 then 251707888 else 302481452)) else (if k < 618609770561 then (if k < 618508845577 then 49205 else 50381220) else (if k < 618609770568 then 13124085 else 264536200))))) else (if k < 619565810185 then (if k < 618626285577 then (if k < 618611605570 then (if k < 618609774664 then (if k < 618609770632 then 12632481 else 49528) else (if k < 618611605569 then 12632560 else 12877960)) else (if k < 618611609665 then (if k < 618611605633 then 12632502 else 251707768) else (if k < 618626285570 then 264290800 else 113295494))) else (if k < 618626289673 then (if k < 618626285641 then (if k < 618626285578 then 12632201 else 12632470) else (if k < 618626289665 then 301990303 else 151044234)) else (if k < 619549295176 then (if k < 619549295168 then 49626 else 164069514) else (if k < 619551130177 then 16826864 else 268485104)))) else (if k < 1099512152129 then (if k < 1099512152066 then (if k < 619683250249 then (if k < 619683250241 then 4243930 else 180404362) else (if k < 619683283008 then 29409754 else 201621647)) else (if k < 1099512152073 then (if k < 1099512152067 then 1056 else 1057) else (if k < 1099512152074 then 302236711 else 1073))) else (if k < 1099512152193 then (if k < 1099512152137 then (if k < 1099512152130 then 50332811 else 50332941) else (if k < 1099512152192 then 50578715 else 252198954)) else (if k < 1099512152641 then (if k < 1099512152640 then 301989944 else 252199053) else (if k < 1099512152704 then 12583359 else 382))))))

private def routeCodePart19 (k : ℕ) : ℕ :=
  (if k < 4398046773260 then (if k < 1099545182722 then (if k < 1099528667202 then (if k < 1099528667138 then (if k < 1099513987075 then (if k < 1099513987074 then 251707894 else 1063) else (if k < 1099513987138 then 1064 else 50332942)) else (if k < 1099528667146 then (if k < 1099528667139 then 503317643 else 1305) else (if k < 1099528667201 then 1308 else 251953196))) else (if k < 1099528671745 then (if k < 1099528667650 then (if k < 1099528667649 then 50331701 else 245900) else (if k < 1099528667713 then 437 else 420)) else (if k < 1099545182210 then (if k < 1099530502147 then 486 else 1309) else (if k < 1099545182211 then 50331690 else 49195)))) else (if k < 1099662626818 then (if k < 1099646111809 then (if k < 1099646107714 then (if k < 1099646107713 then 553648510 else 12828812) else (if k < 1099646107777 then 12583349 else 374)) else (if k < 1099662622723 then (if k < 1099662622722 then 12583398 else 12632205) else (if k < 1099662622786 then 49598 else 553648502))) else (if k < 4398046773256 then (if k < 1100602147330 then (if k < 1100585632321 then 251707865 else 16777702) else (if k < 1100719587394 then 255902169 else 276873689)) else (if k < 4398046773258 then (if k < 4398046773257 then 245825 else 50331804) else (if k < 4398046773259 then 50331813 else 50331832))))) else (if k < 4398046777873 then (if k < 4398046773769 then (if k < 4398046773274 then (if k < 4398046773266 then (if k < 4398046773265 then 50331898 else 50578601) else (if k < 4398046773267 then 50332863 else 50332924)) else (if k < 4398046773330 then (if k < 4398046773329 then 50578695 else 50331847) else (if k < 4398046773768 then 50331908 else 352370762))) else (if k < 4398046773778 then (if k < 4398046773771 then (if k < 4398046773770 then 50332036 else 50332078) else (if k < 4398046773777 then 50332104 else 308)) else (if k < 4398046777864 then (if k < 4398046773841 then 328 else 50331991) else (if k < 4398046777865 then 406896730 else 155189860)))) else (if k < 4398047035472 then (if k < 4398047035408 then (if k < 4398047035402 then (if k < 4398047035401 then 457 else 50577577) else (if k < 4398047035403 then 50331839 else 50331900)) else (if k < 4398047035410 then (if k < 4398047035409 then 245933 else 213) else (if k < 4398047035417 then 289 else 293))) else (if k < 4398047035914 then (if k < 4398047035912 then (if k < 4398047035473 then 301990027 else 50331930) else (if k < 4398047035913 then 50577717 else 100663730)) else (if k < 4398047035921 then (if k < 4398047035920 then 50332108 else 315) else (if k < 4398047035984 then 347 else 301990234))))))

private def routeCodePart20 (k : ℕ) : ℕ :=
  (if k < 4398048870404 then (if k < 4398048608275 then (if k < 4398048608257 then (if k < 4398047297560 then (if k < 4398047297546 then (if k < 4398047040016 then 155189869 else 461) else (if k < 4398047297553 then 50577671 else 1317)) else (if k < 4398047298057 then (if k < 4398047297616 then 246058 else 50577693) else (if k < 4398047298064 then 50577874 else 246140))) else (if k < 4398048608261 then (if k < 4398048608259 then (if k < 4398048608258 then 65 else 159) else (if k < 4398048608260 then 172 else 178)) else (if k < 4398048608267 then (if k < 4398048608266 then 295 else 50332841) else (if k < 4398048608268 then 50332857 else 50332946)))) else (if k < 4398048608779 then (if k < 4398048608770 then (if k < 4398048608331 then (if k < 4398048608330 then 50332935 else 553697479) else (if k < 4398048608769 then 275 else 503316554)) else (if k < 4398048608772 then (if k < 4398048608771 then 302 else 354) else (if k < 4398048608778 then 454 else 251658548))) else (if k < 4398048612874 then (if k < 4398048612865 then (if k < 4398048608842 then 360 else 553697623) else (if k < 4398048612866 then 503316570 else 616)) else (if k < 4398048870402 then (if k < 4398048645633 then 251658697 else 503316596) else (if k < 4398048870403 then 50331817 else 50331833))))) else (if k < 4398048907776 then (if k < 4398048870914 then (if k < 4398048870418 then (if k < 4398048870410 then (if k < 4398048870409 then 50331922 else 174) else (if k < 4398048870411 then 206 else 296)) else (if k < 4398048870474 then (if k < 4398048870473 then 299 else 553648263) else (if k < 4398048870913 then 50331927 else 50577797))) else (if k < 4398048870985 then (if k < 4398048870921 then (if k < 4398048870915 then 50332079 else 50332106) else (if k < 4398048870922 then 394 else 402)) else (if k < 4398048875009 then (if k < 4398048875008 then 301990298 else 402899035) else (if k < 4398048875017 then 50332268 else 464)))) else (if k < 4398049137160 then (if k < 4398049132617 then (if k < 4398049132554 then (if k < 4398049132547 then 301990017 else 50331911) else (if k < 4398049132561 then 1323 else 246060)) else (if k < 4398049133065 then (if k < 4398049133058 then 50577695 else 50577870) else (if k < 4398049133128 then 246163 else 301990259))) else (if k < 4398050705419 then (if k < 4398050705411 then (if k < 4398050705410 then 251904467 else 173) else (if k < 4398050705412 then 225 else 297)) else (if k < 4398050705475 then (if k < 4398050705474 then 251658533 else 553648267) else (if k < 4398050705922 then 50331929 else 251658555))))))

private def routeCodePart21 (k : ℕ) : ℕ :=
  (if k < 4398180732937 then (if k < 4398063812625 then (if k < 4398050972161 then (if k < 4398050967562 then (if k < 4398050710018 then (if k < 4398050705986 then 366 else 553648474) else (if k < 4398050967555 then 251658701 else 251659557)) else (if k < 4398050968066 then (if k < 4398050967618 then 300 else 50331932) else (if k < 4398050968129 then 370 else 553648499))) else (if k < 4398063288850 then (if k < 4398063288338 then (if k < 4398052802563 then 246227 else 298) else (if k < 4398063288339 then 553648260 else 50381094)) else (if k < 4398063550482 then (if k < 4398063550481 then 302039370 else 301990021) else (if k < 4398063550993 then 50331938 else 301990237)))) else (if k < 4398067483138 then (if k < 4398065385994 then (if k < 4398065385482 then (if k < 4398063813136 then 50577692 else 553894265) else (if k < 4398065385483 then 553648261 else 50331939)) else (if k < 4398065648137 then (if k < 4398065647626 then 553648477 else 50331935) else (if k < 4398067482627 then 302236060 else 50331933))) else (if k < 4398180728844 then (if k < 4398180728842 then (if k < 4398180728841 then 302236025 else 855687242) else (if k < 4398180728843 then 100712750 else 100712802)) else (if k < 4398180728851 then (if k < 4398180728850 then 100712902 else 49464) else (if k < 4398180728914 then 49483 else 302039372))))) else (if k < 4398182825995 then (if k < 4398180995089 then (if k < 4398180990987 then (if k < 4398180990985 then (if k < 4398180732946 then 1157677146 else 49607) else (if k < 4398180990986 then 50332037 else 100663727)) else (if k < 4398180990994 then (if k < 4398180990993 then 100663754 else 313) else (if k < 4398180991057 then 333 else 301990233))) else (if k < 4398182825986 then (if k < 4398181253137 then (if k < 4398181253130 then 459 else 50332110) else (if k < 4398181257232 then 246130 else 4440527)) else (if k < 4398182825988 then (if k < 4398182825987 then 100663605 else 100663657) else (if k < 4398182825994 then 50332116 else 251658553)))) else (if k < 4398184923139 then (if k < 4398183088131 then (if k < 4398182830082 then (if k < 4398182826058 then 364 else 553648473) else (if k < 4398182830090 then 100663930 else 251658699)) else (if k < 4398183088201 then (if k < 4398183088138 then 50332114 else 403) else (if k < 4398183092233 then 301990300 else 246225))) else (if k < 4398197768209 then (if k < 4398184927234 then (if k < 4398184923202 then 380 else 553648505) else (if k < 4398197506066 then 463 else 301990222)) else (if k < 4399120253449 then (if k < 4398199603210 then 553894259 else 302236019) else (if k < 4399120253450 then 1161871450 else 167772776))))))

private def routeCodePart22 (k : ℕ) : ℕ :=
  (if k < 4466768347657 then (if k < 4466766512145 then (if k < 4399254470665 then (if k < 4399122350593 then (if k < 4399120515601 then (if k < 4399120515593 then 1162068059 else 155189868) else (if k < 4399120777744 then 4194763 else 246223)) else (if k < 4399122612745 then (if k < 4399122350602 then 910409819 else 255853003) else (if k < 4399124447746 then 465 else 251904463))) else (if k < 4399256567818 then (if k < 4399254470674 then (if k < 4399254470666 then 860078171 else 155189882) else (if k < 4399254732817 then 469 else 467)) else (if k < 4466766512138 then (if k < 4466766512137 then 251658707 else 50332871) else (if k < 4466766512144 then 50332932 else 301991051)))) else (if k < 4466768347145 then (if k < 4466766512649 then (if k < 4466766512208 then (if k < 4466766512152 then 50332954 else 50578717) else (if k < 4466766512648 then 503365690 else 13074566)) else (if k < 4466768347138 then (if k < 4466766512656 then 50332133 else 379) else (if k < 4466768347139 then 503317703 else 1299))) else (if k < 4466768347209 then (if k < 4466768347153 then (if k < 4466768347146 then 301991047 else 50332951) else (if k < 4466768347208 then 50578719 else 553697334)) else (if k < 4466768347650 then (if k < 4466768347649 then 50380859 else 50872821) else (if k < 4466768347656 then 489 else 251904136))))) else (if k < 4466784862729 then (if k < 4466770182658 then (if k < 4466770182154 then (if k < 4466770182146 then (if k < 4466768347720 then 417 else 50381218) else (if k < 4466770182147 then 553649291 else 50332953)) else (if k < 4466770182210 then (if k < 4466770182209 then 50332956 else 251904044) else (if k < 4466770182657 then 50380853 else 295052))) else (if k < 4466783027217 then (if k < 4466770186753 then (if k < 4466770182721 then 49589 else 49572) else (if k < 4466783027216 then 49638 else 503365676)) else (if k < 4466784862217 then (if k < 4466783027728 then 251658297 else 50332029) else (if k < 4466784862218 then 50626614 else 49207)))) else (if k < 4466902302723 then (if k < 4466900467729 then (if k < 4466900467722 then (if k < 4466900467721 then 302039458 else 49653) else (if k < 4466900467728 then 113246697 else 540812)) else (if k < 4466900471824 then (if k < 4466900467792 then 49525 else 50381176) else (if k < 4466902302722 then 12583403 else 62963846))) else (if k < 4466902306825 then (if k < 4466902302730 then (if k < 4466902302729 then 12632539 else 12632200) else (if k < 4466902302793 then 12632469 else 251658655)) else (if k < 4467839992328 then (if k < 4466916982801 then 12632554 else 302039416) else (if k < 4467973947401 then 75989130 else 130072714))))))

private def routeCodePart23 (k : ℕ) : ℕ :=
  (if k < 4947938639874 then (if k < 4947804684354 then (if k < 4947802849794 then (if k < 4947802849297 then (if k < 4947802849289 then (if k < 4947802849283 then 302040196 else 50382118) else (if k < 4947802849290 then 301991045 else 50332962)) else (if k < 4947802849353 then (if k < 4947802849352 then 50578716 else 50823212) else (if k < 4947802849793 then 251659321 else 50577542))) else (if k < 4947804684290 then (if k < 4947802849801 then (if k < 4947802849800 then 472 else 264290444) else (if k < 4947802849864 then 414 else 302039460)) else (if k < 4947804684298 then (if k < 4947804684291 then 553649285 else 50332963) else (if k < 4947804684353 then 50332959 else 245814)))) else (if k < 4947821199362 then (if k < 4947806519299 then (if k < 4947804684802 then (if k < 4947804684801 then 50331703 else 245896) else (if k < 4947804684865 then 438 else 251658658)) else (if k < 4947819364362 then (if k < 4947819364361 then 50332957 else 251707446) else (if k < 4947819364873 then 55 else 301990306))) else (if k < 4947936804867 then (if k < 4947821199874 then (if k < 4947821199363 then 50331692 else 45) else (if k < 4947936804866 then 553697661 else 50331782)) else (if k < 4947936804874 then (if k < 4947936804873 then 475 else 136) else (if k < 4947936804937 then 405 else 50332063))))) else (if k < 35184372351048 then (if k < 8796095381513 then (if k < 4948876329481 then (if k < 4947938639938 then (if k < 4947938639875 then 252199052 else 49593) else (if k < 4947953319946 then 503366008 else 553697656)) else (if k < 8796093546513 then (if k < 8796093546512 then 4194794 else 302530602) else (if k < 8796093547024 then 251658296 else 50332030))) else (if k < 8796097216515 then (if k < 8796095382025 then (if k < 8796095381514 then 302284844 else 53) else (if k < 8796097216514 then 50332068 else 302284842)) else (if k < 8796227502097 then (if k < 8796097217026 then 43 else 553697662) else (if k < 8796229337098 then 50332022 else 503316854)))) else (if k < 35184372355145 then (if k < 35184372351057 then (if k < 35184372351050 then (if k < 35184372351049 then 364953674 else 62914948) else (if k < 35184372351051 then 62914990 else 62915016)) else (if k < 35184372351121 then (if k < 35184372351058 then 12583220 else 12583240) else (if k < 35184372355144 then 332 else 427868250))) else (if k < 35184372613194 then (if k < 35184372613192 then (if k < 35184372355153 then 176161380 else 12583369) else (if k < 35184372613193 then 63160629 else 113246642)) else (if k < 35184372613201 then (if k < 35184372613200 then 62915020 else 12583227) else (if k < 35184372613264 then 12583259 else 335))))))

private def routeCodePart24 (k : ℕ) : ℕ :=
  (if k < 35184388866059 then (if k < 35184374448201 then (if k < 35184374186058 then (if k < 35184374186049 then (if k < 35184372875337 then (if k < 35184372617296 then 176161389 else 12583373) else (if k < 35184372875344 then 63160786 else 12829052)) else (if k < 35184374186051 then (if k < 35184374186050 then 515899466 else 62964014) else (if k < 35184374186052 then 62964066 else 12583366))) else (if k < 35184374190154 then (if k < 35184374186122 then (if k < 35184374186059 then 264241460 else 12583272) else (if k < 35184374190145 then 251658572 else 1082179674)) else (if k < 35184374448194 then (if k < 35184374448193 then 264241609 else 63160709) else (if k < 35184374448195 then 62914991 else 62915018)))) else (if k < 35184376283203 then (if k < 35184374710345 then (if k < 35184374448265 then (if k < 35184374448202 then 264241546 else 12583314) else (if k < 35184374452297 then 348 else 12583376)) else (if k < 35184374714440 then (if k < 35184374710408 then 12829075 else 301990260) else (if k < 35184376283202 then 264487379 else 264241467))) else (if k < 35184376545409 then (if k < 35184376287298 then (if k < 35184376283266 then 12583278 else 251658575) else (if k < 35184376545346 then 264241613 else 12583282)) else (if k < 35184388866057 then (if k < 35184376549441 then 553648500 else 12829139) else (if k < 35184388866058 then 603979850 else 113295662))))) else (if k < 35184389390416 then (if k < 35184389128202 then (if k < 35184388866130 then (if k < 35184388866066 then (if k < 35184388866060 then 113295714 else 113295814) else (if k < 35184388866067 then 312 else 331)) else (if k < 35184388870162 then (if k < 35184388870153 then 301990220 else 1170260058) else (if k < 35184389128201 then 455 else 62914949))) else (if k < 35184389128273 then (if k < 35184389128209 then (if k < 35184389128203 then 113246639 else 113246666) else (if k < 35184389128210 then 12583225 else 12583245)) else (if k < 35184389390346 then (if k < 35184389132305 then 50331996 else 12583371) else (if k < 35184389390353 then 62915022 else 12829042)))) else (if k < 35184390967298 then (if k < 35184390963204 then (if k < 35184390963202 then (if k < 35184389394448 then 251658612 else 264241615) else (if k < 35184390963203 then 113246517 else 113246569)) else (if k < 35184390963211 then (if k < 35184390963210 then 62915028 else 264241465) else (if k < 35184390963274 then 12583276 else 553648476))) else (if k < 35184393060355 then (if k < 35184391225354 then (if k < 35184390967306 then 113246842 else 264241611) else (if k < 35184391225417 then 12583315 else 416)) else (if k < 35184405643282 then (if k < 35184393060418 then 12583292 else 372) else (if k < 35184405905425 then 301990223 else 553894260))))))

private def routeCodePart25 (k : ℕ) : ℕ :=
  (if k < 35253108605008 then (if k < 35253092089929 then (if k < 35185447927873 then (if k < 35185446092872 then (if k < 35185445830730 then (if k < 35185445830729 then 50332020 else 1182842970) else (if k < 35185445830738 then 180355688 else 25215431)) else (if k < 35185446092881 then (if k < 35185446092873 then 1183039579 else 176161388) else (if k < 35185446355024 then 25166283 else 276824527))) else (if k < 35185462607881 then (if k < 35185448190025 then (if k < 35185447927882 then 931381339 else 276824523) else (if k < 35185450025026 then 12583377 else 25166287)) else (if k < 35185462870033 then (if k < 35185462607890 then 881049691 else 12583381) else (if k < 35253092089928 then 12583379 else 491654)))) else (if k < 35253095759937 then (if k < 35253093924936 then (if k < 35253093924929 then (if k < 35253092089936 then 62915045 else 12583291) else (if k < 35253093924930 then 63455733 else 12583401)) else (if k < 35253093925000 then (if k < 35253093924937 then 264487048 else 12583329) else (if k < 35253093929032 then 376 else 12583408))) else (if k < 35253108604937 then (if k < 35253095760001 then (if k < 35253095759938 then 12877964 else 12632501) else (if k < 35253095764033 then 49526 else 12632550)) else (if k < 35253108604944 then (if k < 35253108604938 then 12632565 else 100663785) else (if k < 35253108604945 then 13123724 else 12632437))))) else (if k < 35734128427144 then (if k < 35253125120017 then (if k < 35253110439945 then (if k < 35253110439938 then (if k < 35253108609040 then 50332024 else 491) else (if k < 35253110439939 then 50380934 else 49627)) else (if k < 35253110440009 then (if k < 35253110439946 then 49288 else 49557) else (if k < 35253110444041 then 50381215 else 49642))) else (if k < 35254182084625 then (if k < 35254165569616 then (if k < 35254165569608 then 50381174 else 55017610) else (if k < 35254167404617 then 29360619 else 29409770)) else (if k < 35734128427080 then (if k < 35734128427073 then 4243932 else 63160454) else (if k < 35734128427081 then 251707532 else 12583326)))) else (if k < 35734144942090 then (if k < 35734130262145 then (if k < 35734130262081 then (if k < 35734128431176 then 251707766 else 264290790) else (if k < 35734130262082 then 252149896 else 12583350)) else (if k < 35734144942082 then (if k < 35734130266177 then 251658616 else 264241648) else (if k < 35734144942089 then 62914694 else 12583048))) else (if k < 35734146777091 then (if k < 35734144946185 then (if k < 35734144942153 then 12583317 else 251707807) else (if k < 35734146777090 then 251707882 else 264781964)) else (if k < 35734146781186 then (if k < 35734146777154 then 441 else 503316856) else (if k < 35734161457162 then 251658731 else 503366006))))))

private def routeCodePart26 (k : ℕ) : ℕ :=
  (if k < 281474979070529 then (if k < 39582422794243 then (if k < 39582419128336 then (if k < 39582419124234 then (if k < 35735218421770 then (if k < 35735203741762 then 281068010 else 281018859) else (if k < 39582419124233 then 255902172 else 113492102)) else (if k < 39582419124241 then (if k < 39582419124240 then 113246680 else 12828813) else (if k < 39582419124304 then 12583287 else 302039414))) else (if k < 39582420959242 then (if k < 39582420959235 then (if k < 39582420959234 then 473 else 113246342) else (if k < 39582420959241 then 113246683 else 12583049)) else (if k < 39582420963337 then (if k < 39582420959305 then 12583318 else 302039455) else (if k < 39582422794242 then 474 else 12583053)))) else (if k < 281474976973385 then (if k < 39582437474314 then (if k < 39582422798338 then (if k < 39582422794306 then 12583358 else 553697654) else (if k < 39582435639313 then 251658713 else 301990264)) else (if k < 39583494438922 then (if k < 39583492603921 then 553648504 else 476) else (if k < 281474976973384 then 251658716 else 432062554))) else (if k < 281474977235536 then (if k < 281474977235528 then (if k < 281474976973393 then 180355684 else 16777673) else (if k < 281474977235529 then 180355693 else 180355694)) else (if k < 281474978808394 then (if k < 281474978808385 then 16777677 else 1086373978) else (if k < 281474979070528 then 268435913 else 884998235))))) else (if k < 281475111190601 then (if k < 281474993750537 then (if k < 281474981167681 then (if k < 281474979332680 then (if k < 281474979070537 then 79692396 else 16777680) else (if k < 281474980905538 then 268681683 else 268435917)) else (if k < 281474993488402 then (if k < 281474993488393 then 17023443 else 1174454362) else (if k < 281474993750536 then 4194759 else 935329883))) else (if k < 281475110928457 then (if k < 281474995585537 then (if k < 281474993750545 then 167772780 else 16777675) else (if k < 281474995585546 then 1186988123 else 268435915)) else (if k < 281475110928466 then (if k < 281475110928458 then 1187037274 else 176161384) else (if k < 281475111190600 then 29409735 else 922746971)))) else (if k < 281475127705618 then (if k < 281475113025610 then (if k < 281475111452752 then (if k < 281475111190609 then 180355692 else 29360587) else (if k < 281475113025601 then 281018831 else 1174405211)) else (if k < 281475115122754 then (if k < 281475113287753 then 281018827 else 16777681) else (if k < 281475127705609 then 29360591 else 1086324827))) else (if k < 281543715062281 then (if k < 281543700382273 then (if k < 281543698547272 then 16777685 else 16777712) else (if k < 281543713227280 then 16826854 else 4194795)) else (if k < 281543832502345 then (if k < 281543830667344 then 4243946 else 25166315) else (if k < 281543847182353 then 25215466 else 49628))))))

private def routeCodePart27 (k : ℕ) : ℕ :=
  (if k < 18014467229221448 then (if k < 18014467229220872 then (if k < 316659351158857 then (if k < 282024867004489 then (if k < 282024749564425 then (if k < 282024734884417 then 268485094 else 268435952) else (if k < 282024751399426 then 255902186 else 255853035)) else (if k < 282024883519498 then (if k < 282024868839490 then 276873706 else 276824555) else (if k < 316659349323856 then 251707868 else 29360601))) else (if k < 18014467229220865 then (if k < 316659365838865 then (if k < 316659352993858 then 29360602 else 281018841) else (if k < 316659367673866 then 29360604 else 281018844)) else (if k < 18014467229220867 then (if k < 18014467229220866 then 1092 else 1103) else (if k < 18014467229220868 then 1121 else 1375)))) else (if k < 18014467229220889 then (if k < 18014467229220880 then (if k < 18014467229220874 then (if k < 18014467229220873 then 12584005 else 12584323) else (if k < 18014467229220875 then 12584365 else 1447)) else (if k < 18014467229220882 then (if k < 18014467229220881 then 1330 else 1457) else (if k < 18014467229220888 then 1451 else 12829822))) else (if k < 18014467229220944 then (if k < 18014467229220937 then (if k < 18014467229220936 then 1474 else 113296779) else (if k < 18014467229220938 then 12633587 else 50653)) else (if k < 18014467229220952 then (if k < 18014467229220945 then 113247671 else 1505) else (if k < 18014467229221008 then 247278 else 1521))))) else (if k < 18014467231055874 then (if k < 18014467229483024 then (if k < 18014467229483010 then (if k < 18014467229221456 then (if k < 18014467229221449 then 546 else 113259140) else (if k < 18014467229225544 then 576 else 630)) else (if k < 18014467229483017 then (if k < 18014467229483011 then 1122 else 1340) else (if k < 18014467229483018 then 12584239 else 12584254))) else (if k < 18014467229483081 then (if k < 18014467229483032 then (if k < 18014467229483025 then 1329 else 1360) else (if k < 18014467229483080 then 1365 else 50487)) else (if k < 18014467229483592 then (if k < 18014467229483088 then 12584278 else 1374) else (if k < 18014467231055873 then 12584512 else 264242245)))) else (if k < 18014467231055890 then (if k < 18014467231055881 then (if k < 18014467231055876 then (if k < 18014467231055875 then 12584237 else 12584289) else (if k < 18014467231055880 then 12584319 else 314573897)) else (if k < 18014467231055883 then (if k < 18014467231055882 then 1110 else 1130) else (if k < 18014467231055889 then 1449 else 113493112))) else (if k < 18014467231055939 then (if k < 18014467231055937 then (if k < 18014467231055936 then 1468 else 264242250) else (if k < 18014467231055938 then 12633476 else 12633518)) else (if k < 18014467231055945 then (if k < 18014467231055944 then 50632 else 113493382) else (if k < 18014467231055946 then 12584436 else 1503))))))

private def routeCodePart28 (k : ℕ) : ℕ :=
  (if k < 18014467233153664 then (if k < 18014467231318096 then (if k < 18014467231318025 then (if k < 18014467231056450 then (if k < 18014467231056448 then (if k < 18014467231056009 then 113788038 else 50661) else (if k < 18014467231056449 then 12694021 else 12694128)) else (if k < 18014467231318018 then (if k < 18014467231056457 then 12681784 else 12596780) else (if k < 18014467231318019 then 264242479 else 12584291))) else (if k < 18014467231318081 then (if k < 18014467231318032 then (if k < 18014467231318026 then 1131 else 1420) else (if k < 18014467231318033 then 251905147 else 1422)) else (if k < 18014467231318088 then (if k < 18014467231318082 then 12633479 else 12633487) else (if k < 18014467231318089 then 1417 else 12584345)))) else (if k < 18014467233153034 then (if k < 18014467231322688 then (if k < 18014467231318593 then (if k < 18014467231318152 then 247185 else 12633509) else (if k < 18014467231318600 then 556 else 547)) else (if k < 18014467233153027 then (if k < 18014467233153026 then 642 else 264242481) else (if k < 18014467233153033 then 1381 else 12829819))) else (if k < 18014467233153152 then (if k < 18014467233153090 then (if k < 18014467233153089 then 1391 else 12584304) else (if k < 18014467233153097 then 1460 else 12830065)) else (if k < 18014467233153600 then (if k < 18014467233153153 then 252150925 else 50623) else (if k < 18014467233153601 then 12829179 else 543))))) else (if k < 18014467245998096 then (if k < 18014467245735961 then (if k < 18014467245735946 then (if k < 18014467245735944 then (if k < 18014467233157696 then 516 else 577) else (if k < 18014467245735945 then 264291402 else 12584324)) else (if k < 18014467245735953 then (if k < 18014467245735952 then 12584366 else 12830005) else (if k < 18014467245735954 then 12584370 else 12584396))) else (if k < 18014467245736464 then (if k < 18014467245736017 then (if k < 18014467245736016 then 247250 else 113738886) else (if k < 18014467245736456 then 1509 else 100774405)) else (if k < 18014467245998089 then (if k < 18014467245736465 then 12842519 else 13884) else (if k < 18014467245998090 then 12584327 else 12584335)))) else (if k < 18014467247833097 then (if k < 18014467245998601 then (if k < 18014467245998104 then (if k < 18014467245998097 then 251659632 else 12584349) else (if k < 18014467245998160 then 247206 else 1445)) else (if k < 18014467247833090 then (if k < 18014467245998608 then 50344492 else 514) else (if k < 18014467247833091 then 264291639 else 50539))) else (if k < 18014467247833161 then (if k < 18014467247833105 then (if k < 18014467247833098 then 264242569 else 12584371) else (if k < 18014467247833160 then 247191 else 252200073)) else (if k < 18014467247833602 then (if k < 18014467247833601 then 1464 else 532) else (if k < 18014467247833608 then 584 else 258567))))))

private def routeCodePart29 (k : ℕ) : ℕ :=
  (if k < 18014468436918345 then (if k < 18014467365273672 then (if k < 18014467363176521 then (if k < 18014467262513168 then (if k < 18014467247837697 then (if k < 18014467247833672 then 533 else 525) else (if k < 18014467247837704 then 639 else 557)) else (if k < 18014467262513680 then (if k < 18014467262513169 then 252200077 else 1471) else (if k < 18014467363176520 then 50332164 else 113357317))) else (if k < 18014467363438665 then (if k < 18014467363176592 then (if k < 18014467363176528 then 113357424 else 12830231) else (if k < 18014467363438664 then 542270 else 50590228)) else (if k < 18014467365273665 then (if k < 18014467363438672 then 62927404 else 12583426) else (if k < 18014467365273666 then 62927380 else 12595784)))) else (if k < 18014467379957768 then (if k < 18014467379953673 then (if k < 18014467365273736 then (if k < 18014467365273673 then 519 else 12595733) else (if k < 18014467365277768 then 513 else 12595757)) else (if k < 18014467379953681 then (if k < 18014467379953680 then 113259028 else 507) else (if k < 18014467379953744 then 508 else 50332161))) else (if k < 18014468302963272 then (if k < 18014468302701128 then (if k < 18014467379957776 then 638 else 585) else (if k < 18014468302701129 then 180466289 else 180466290)) else (if k < 18014468319478288 then (if k < 18014468304798280 then 180368002 else 16790061) else (if k < 18014468436918344 then 4207177 else 117699198))))) else (if k < 18014535965474825 then (if k < 18014535950794817 then (if k < 18014535948959816 then (if k < 18014535948959753 then (if k < 18014535948959746 then 180367999 else 1341) else (if k < 18014535948959760 then 50332992 else 1347)) else (if k < 18014535950794761 then (if k < 18014535950794754 then 50333002 else 251659584) else (if k < 18014535950794768 then 1361 else 1364))) else (if k < 18014535952629825 then (if k < 18014535952629762 then (if k < 18014535950794824 then 50519 else 1373) else (if k < 18014535952629769 then 251659587 else 251659604)) else (if k < 18014535952629888 then (if k < 18014535952629832 then 1370 else 50578809) else (if k < 18014535952630336 then 50558 else 1540)))) else (if k < 18014535981989904 then (if k < 18014535967309833 then (if k < 18014535965475336 then (if k < 18014535965474832 then 1367 else 251659610) else (if k < 18014535967309826 then 13124149 else 251708746)) else (if k < 18014535967309896 then (if k < 18014535967309840 then 251659613 else 503563641) else (if k < 18014535967310344 then 1405 else 12878339))) else (if k < 18014536099430416 then (if k < 18014536084750408 then (if k < 18014536082915400 then 1406 else 541237) else (if k < 18014536099430409 then 295427 else 100958773)) else (if k < 18014948265558018 then (if k < 18014948265558017 then 251659780 else 553649221) else (if k < 18014948265558019 then 50332973 else 50333025))))))

private def routeCodePart30 (k : ℕ) : ℕ :=
  (if k < 18014948265820225 then (if k < 18014948265558153 then (if k < 18014948265558081 then (if k < 18014948265558027 then (if k < 18014948265558025 then (if k < 18014948265558024 then 50333055 else 251659337) else (if k < 18014948265558026 then 50332758 else 50332778)) else (if k < 18014948265558034 then (if k < 18014948265558033 then 50333097 else 12829816) else (if k < 18014948265558080 then 50333116 else 50381898))) else (if k < 18014948265558089 then (if k < 18014948265558083 then (if k < 18014948265558082 then 50382212 else 50382254) else (if k < 18014948265558088 then 50382280 else 63161734)) else (if k < 18014948265558097 then (if k < 18014948265558090 then 50333172 else 50333151) else (if k < 18014948265558152 then 12830179 else 13124742)))) else (if k < 18014948265562689 then (if k < 18014948265558600 then (if k < 18014948265558593 then (if k < 18014948265558592 then 50382309 else 61957) else (if k < 18014948265558594 then 62064 else 62008)) else (if k < 18014948265558664 then (if k < 18014948265558601 then 12842516 else 50345516) else (if k < 18014948265562688 then 13125173 else 62065))) else (if k < 18014948265820169 then (if k < 18014948265820162 then (if k < 18014948265562696 then 62066 else 62069) else (if k < 18014948265820163 then 1328 else 1343)) else (if k < 18014948265820176 then (if k < 18014948265820170 then 1133 else 1346) else (if k < 18014948265820177 then 251659571 else 1362))))) else (if k < 18014948267393090 then (if k < 18014948265820744 then (if k < 18014948265820240 then (if k < 18014948265820232 then (if k < 18014948265820226 then 50484 else 50504) else (if k < 18014948265820233 then 1338 else 1368)) else (if k < 18014948265820736 then (if k < 18014948265820296 then 12830074 else 50555) else (if k < 18014948265820737 then 12841495 else 12860))) else (if k < 18014948267393028 then (if k < 18014948267393026 then (if k < 18014948267393025 then 1538 else 1097) else (if k < 18014948267393027 then 1112 else 1136)) else (if k < 18014948267393035 then (if k < 18014948267393034 then 1409 else 1144) else (if k < 18014948267393089 then 1466 else 50333062)))) else (if k < 18014948267655171 then (if k < 18014948267393601 then (if k < 18014948267393153 then (if k < 18014948267393091 then 50333104 else 1494) else (if k < 18014948267393154 then 50627718 else 50648)) else (if k < 18014948267397697 then (if k < 18014948267393602 then 50345492 else 13896) else (if k < 18014948267655170 then 281018997 else 251659373))) else (if k < 18014948267655234 then (if k < 18014948267655178 then (if k < 18014948267655177 then 1380 else 12584057) else (if k < 18014948267655233 then 1421 else 1416)) else (if k < 18014948267655296 then (if k < 18014948267655241 then 1424 else 12584347) else (if k < 18014948267655297 then 251905164 else 50590))))))

private def routeCodePart31 (k : ℕ) : ℕ :=
  (if k < 18014948284170242 then (if k < 18014948282073609 then (if k < 18014948282073090 then (if k < 18014948269490178 then (if k < 18014948267655808 then (if k < 18014948267655745 then 259591 else 13845) else (if k < 18014948267659840 then 542211 else 12931)) else (if k < 18014948269490242 then (if k < 18014948269490179 then 1331 else 1383) else (if k < 18014948282073089 then 1402 else 503366730))) else (if k < 18014948282073099 then (if k < 18014948282073097 then (if k < 18014948282073091 then 50332974 else 50333026) else (if k < 18014948282073098 then 12584325 else 1455)) else (if k < 18014948282073161 then (if k < 18014948282073106 then 1482 else 12584398) else (if k < 18014948282073601 then 113247733 else 111140)))) else (if k < 18014948282335249 then (if k < 18014948282335234 then (if k < 18014948282077696 then (if k < 18014948282073610 then 12596851 else 13864) else (if k < 18014948282077705 then 306196572 else 255951417)) else (if k < 18014948282335241 then (if k < 18014948282335235 then 251708724 else 50536) else (if k < 18014948282335242 then 251659656 else 1428))) else (if k < 18014948282335752 then (if k < 18014948282335305 then (if k < 18014948282335304 then 12830115 else 251954312) else (if k < 18014948282335746 then 50593 else 12840)) else (if k < 18014948282335816 then (if k < 18014948282335753 then 12841480 else 12815) else (if k < 18014948282339848 then 13125137 else 12852))))) else (if k < 18014948399775810 then (if k < 18014948298850313 then (if k < 18014948284170306 then (if k < 18014948284170250 then (if k < 18014948284170243 then 251659578 else 1389) else (if k < 18014948284170305 then 1443 else 296072)) else (if k < 18014948284170754 then (if k < 18014948284170753 then 50614 else 12808) else (if k < 18014948284170817 then 12826 else 296465))) else (if k < 18014948399513665 then (if k < 18014948298850825 then (if k < 18014948298850314 then 12584076 else 1461) else (if k < 18014948399513664 then 12584464 else 616820811)) else (if k < 18014948399513737 then (if k < 18014948399513673 then 12694052 else 12584563) else (if k < 18014948399775809 then 542250 else 12915)))) else (if k < 18014948401614913 then (if k < 18014948399779912 then (if k < 18014948399775817 then (if k < 18014948399775816 then 12595752 else 258568) else (if k < 18014948399775880 then 12595727 else 12797)) else (if k < 18014948401610818 then (if k < 18014948401610817 then 12595764 else 251904520) else (if k < 18014948401610881 then 12595738 else 251658749))) else (if k < 18014948416290889 then (if k < 18014948416290825 then (if k < 18014948416290818 then 264241716 else 12823) else (if k < 18014948416290826 then 264254983 else 12810)) else (if k < 18014948416294921 then (if k < 18014948416294913 then 12819 else 12928) else (if k < 18014949339038272 then 12929 else 331362396))))))

private def routeCodePart32 (k : ℕ) : ℕ :=
  (if k < 18015017018327560 then (if k < 18015016987131976 then (if k < 18015016985296898 then (if k < 18014949341135425 then (if k < 18014949339300416 then (if k < 18014949339038281 then 79753844 else 281117241) else (if k < 18014949339300424 then 12841600 else 16790068)) else (if k < 18014949473255497 then (if k < 18014949473255489 then 268436020 else 29373056) else (if k < 18014949473288256 then 281019009 else 12432))) else (if k < 18015016985296968 then (if k < 18015016985296912 then (if k < 18015016985296905 then 301991232 else 301991249) else (if k < 18015016985296961 then 50333012 else 50382167)) else (if k < 18015016987131913 then (if k < 18015016987131906 then 50333021 else 553649489) else (if k < 18015016987131969 then 1432 else 50333082)))) else (if k < 18015017001812040 then (if k < 18015016988966977 then (if k < 18015016987132480 then (if k < 18015016987132032 then 50578844 else 301991332) else (if k < 18015016988966914 then 50345485 else 503317844)) else (if k < 18015017001811977 then (if k < 18015017001811970 then 1395 else 553649495) else (if k < 18015017001811984 then 251659674 else 251659635))) else (if k < 18015017003647041 then (if k < 18015017003646978 then (if k < 18015017001812488 then 50333090 else 13124113) else (if k < 18015017003646985 then 503317853 else 251905436)) else (if k < 18015017003647552 then (if k < 18015017003647489 then 251708834 else 295441) else (if k < 18015017018327049 then 50872854 else 1444))))) else (if k < 18015498038149185 then (if k < 18015498021634113 then (if k < 18015017135767561 then (if k < 18015017121087553 then (if k < 18015017119252552 then 295442 else 541201) else (if k < 18015017121087616 then 12878353 else 541202)) else (if k < 18015498021634050 then (if k < 18015017135767624 then 251672077 else 50627094) else (if k < 18015498021634057 then 301991235 else 301991252))) else (if k < 18015498023469058 then (if k < 18015498021634176 then (if k < 18015498021634120 then 50333018 else 247161) else (if k < 18015498021634624 then 301991294 else 50333188)) else (if k < 18015498038149122 then (if k < 18015498023469121 then 553649492 else 50333043) else (if k < 18015498038149129 then 503317850 else 503317875)))) else (if k < 18015498155593792 then (if k < 18015498054664194 then (if k < 18015498038149696 then (if k < 18015498038149633 then 50382244 else 12583440) else (if k < 18015498039984130 then 50577938 else 251905401)) else (if k < 18015498155589697 then (if k < 18015498054664705 then 553649534 else 49691) else (if k < 18015498155589760 then 528 else 492059))) else (if k < 18015499229069377 then (if k < 18015498172104769 then (if k < 18015498172104706 then 4686391 else 503330308) else (if k < 18015499095114304 then 50332178 else 492087)) else (if k < 18018796556255241 then (if k < 18018796556255240 then 25215543 else 50332746) else (if k < 18018796556255242 then 50333060 else 50333102))))))

private def routeCodePart33 (k : ℕ) : ℕ :=
  (if k < 18018796558090755 then (if k < 18018796556517393 then (if k < 18018796556255753 then (if k < 18018796556255257 then (if k < 18018796556255249 then (if k < 18018796556255248 then 50333128 else 50578741) else (if k < 18018796556255250 then 100664754 else 50333132)) else (if k < 18018796556255313 then (if k < 18018796556255312 then 50578898 else 13075590) else (if k < 18018796556255752 then 50333157 else 100725253))) else (if k < 18018796556259848 then (if k < 18018796556255761 then (if k < 18018796556255760 then 100676208 else 100922903) else (if k < 18018796556255824 then 50345532 else 13076021)) else (if k < 18018796556517386 then (if k < 18018796556517385 then 155202161 else 1332) else (if k < 18018796556517392 then 1352 else 1339)))) else (if k < 18018796558090243 then (if k < 18018796556517897 then (if k < 18018796556517456 then (if k < 18018796556517400 then 1371 else 247164) else (if k < 18018796556517896 then 1403 else 100921879)) else (if k < 18018796558090241 then (if k < 18018796556517904 then 50344508 else 12800) else (if k < 18018796558090242 then 503317578 else 50382126))) else (if k < 18018796558090251 then (if k < 18018796558090249 then (if k < 18018796558090244 then 50382178 else 1478) else (if k < 18018796558090250 then 100664709 else 50333103)) else (if k < 18018796558090314 then (if k < 18018796558090313 then 50333130 else 62916085) else (if k < 18018796558090753 then 1513 else 61988))))) else (if k < 18018796558352968 then (if k < 18018796558352393 then (if k < 18018796558094857 then (if k < 18018796558094848 then (if k < 18018796558090762 then 62021 else 50345512) else (if k < 18018796558094849 then 61532 else 62068)) else (if k < 18018796558352386 then (if k < 18018796558127616 then 62009 else 61570) else (if k < 18018796558352387 then 251659572 else 1384))) else (if k < 18018796558352457 then (if k < 18018796558352401 then (if k < 18018796558352394 then 1418 else 1426) else (if k < 18018796558352456 then 247187 else 251905160)) else (if k < 18018796558352904 then (if k < 18018796558352898 then 1441 else 50344488) else (if k < 18018796558352905 then 258566 else 12838)))) else (if k < 18018796560187969 then (if k < 18018796560187457 then (if k < 18018796560187395 then (if k < 18018796560187394 then 13075985 else 251659579) else (if k < 18018796560187402 then 1390 else 1394)) else (if k < 18018796560187905 then (if k < 18018796560187458 then 12633228 else 50613) else (if k < 18018796560187906 then 12791 else 12829))) else (if k < 18018796573032464 then (if k < 18018796572770321 then (if k < 18018796560192001 then 12633616 else 12861) else (if k < 18018796572770322 then 50578566 else 1496)) else (if k < 18018796573032976 then (if k < 18018796573032465 then 264291468 else 1438) else (if k < 18018796574867465 then 12830211 else 246920))))))

private def routeCodePart34 (k : ℕ) : ℕ :=
  (if k < 18018865279664193 then (if k < 18018797629735432 then (if k < 18018796690472977 then (if k < 18018796690210833 then (if k < 18018796690210824 then (if k < 18018796574867977 then 1462 else 247313) else (if k < 18018796690210825 then 566489163 else 100774436)) else (if k < 18018796690472970 then (if k < 18018796690210897 then 50579010 else 493098) else (if k < 18018796690472976 then 100676136 else 258551))) else (if k < 18018796692307978 then (if k < 18018796692307970 then (if k < 18018796690477072 then 12792 else 12848) else (if k < 18018796692307977 then 100676119 else 12806)) else (if k < 18018796692312073 then (if k < 18018796692308041 then 12825 else 50344467) else (if k < 18018796706988049 then 12841 else 301990397)))) else (if k < 18018865275994632 then (if k < 18018797631832585 then (if k < 18018797629997576 then (if k < 18018797629735433 then 419442780 else 167834228) else (if k < 18018797629997584 then 100921984 else 4207152)) else (if k < 18018865275994121 then (if k < 18018797763952649 then 4207145 else 155202176) else (if k < 18018865275994128 then 50333015 else 301991258))) else (if k < 18018865277829192 then (if k < 18018865277829129 then (if k < 18018865277829122 then 13074997 else 553698647) else (if k < 18018865277829136 then 301991322 else 301991283)) else (if k < 18018865279664130 then (if k < 18018865277829640 then 1442 else 13074961) else (if k < 18018865279664137 then 553649498 else 553649523))))) else (if k < 18019346314166274 then (if k < 18018865411784713 then (if k < 18018865294344201 then (if k < 18018865279664704 then (if k < 18018865279664641 then 50596 else 295440) else (if k < 18018865292509200 then 50627090 else 302040484)) else (if k < 18018865409949705 then (if k < 18018865294344712 then 251659682 else 541206) else (if k < 18018865409949712 then 49710 else 541200))) else (if k < 18019346312331273 then (if k < 18018865426464784 then (if k < 18018865411784776 then 12632593 else 295446) else (if k < 18019346312331266 then 50872850 else 302040394)) else (if k < 18019346312331336 then (if k < 18019346312331280 then 301991261 else 553895289) else (if k < 18019346312331784 then 50333053 else 492035)))) else (if k < 18019346330681346 then (if k < 18019346314166848 then (if k < 18019346314166337 then (if k < 18019346314166281 then 553649501 else 302237084) else (if k < 18019346314166785 then 302040482 else 246289)) else (if k < 18019346328846345 then (if k < 18019346316001282 then 50823702 else 302237049) else (if k < 18019346328846856 then 301991330 else 492054))) else (if k < 18019346446286920 then (if k < 18019346446286850 then (if k < 18019346330681857 then 553698685 else 526) else (if k < 18019346446286857 then 565 else 529)) else (if k < 18019346448121921 then (if k < 18019346448121858 then 50823694 else 49667) else (if k < 18019346462801929 then 49686 else 50381334))))))

private def routeCodePart35 (k : ℕ) : ℕ :=
  (if k < 18049582898610186 then (if k < 18049582883668033 then (if k < 18049582881833033 then (if k < 18023194606699009 then (if k < 18023194604864008 then (if k < 18023194604863497 then 50333054 else 50333092) else (if k < 18023194606698498 then 246290 else 553698686)) else (if k < 18023194738819081 then (if k < 18023194736984080 then 539 else 50823707) else (if k < 18049582881833032 then 530 else 113308165))) else (if k < 18049582881837128 then (if k < 18049582881833041 then (if k < 18049582881833040 then 113259120 else 100910615) else (if k < 18049582881833104 then 50333244 else 50873918)) else (if k < 18049582882095177 then (if k < 18049582882095176 then 176173681 else 113504791) else (if k < 18049582882095184 then 62927420 else 12595712)))) else (if k < 18049582885765186 then (if k < 18049582883930184 then (if k < 18049582883668042 then (if k < 18049582883668035 then 12644900 else 12644933) else (if k < 18049582883930178 then 50333224 else 62927400)) else (if k < 18049582883930248 then (if k < 18049582883930185 then 12841478 else 12595750) else (if k < 18049582885765185 then 542207 else 12595703))) else (if k < 18049582898348041 then (if k < 18049582885769281 then (if k < 18049582885765249 then 12595741 else 296442) else (if k < 18049582898348040 then 12595773 else 307275)) else (if k < 18049582898348050 then (if k < 18049582898348049 then 113357348 else 50591298) else (if k < 18049582898352145 then 1603 else 62022))))) else (if k < 18049651603406920 then (if k < 18049582900445257 then (if k < 18049582898614288 then (if k < 18049582898610193 then (if k < 18049582898610192 then 113259048 else 12841463) else (if k < 18049582898610256 then 12595704 else 493055)) else (if k < 18049582900445193 then (if k < 18049582900445186 then 12595760 else 113259031) else (if k < 18049582900445194 then 12595718 else 12595737))) else (if k < 18049583955574856 then (if k < 18049583955312712 then (if k < 18049582915125265 then 542219 else 247290) else (if k < 18049583955312713 then 432025692 else 180417140)) else (if k < 18049583957409865 then (if k < 18049583955574864 then 113504896 else 25178672) else (if k < 18049651601571912 then 25178665 else 492085)))) else (if k < 18049651634602000 then (if k < 18049651618086921 then (if k < 18049651605241984 then (if k < 18049651605241921 then 492049 else 12878352) else (if k < 18049651605246016 then 541211 else 4735543)) else (if k < 18049651619921929 then (if k < 18049651618086928 then 558 else 13124112) else (if k < 18049651619921992 then 49681 else 295438))) else (if k < 18050132639744128 then (if k < 18050132637909064 then (if k < 18049652676886600 then 295451 else 4489775) else (if k < 18050132639744065 then 13074947 else 12829201)) else (if k < 18050132654424073 then (if k < 18050132639748160 then 492050 else 4686390) else (if k < 18050132654424136 then 12583441 else 246294))))))

private def routeCodePart36 (k : ℕ) : ℕ :=
  (if k < 144115256795594760 then (if k < 18295873490387521 then (if k < 18053980930441288 then (if k < 18050133711388744 then (if k < 18050132656263169 then (if k < 18050132656259137 then 515 else 534) else (if k < 18050132670939145 then 559 else 49682)) else (if k < 18053980928606224 then (if k < 18050133713223745 then 246319 else 25215535) else (if k < 18053980930441225 then 302003716 else 302003725))) else (if k < 18053980945121296 then (if k < 18053980932276289 then (if k < 18053980932276226 then 50577942 else 553661956) else (if k < 18053980932280321 then 50381330 else 567)) else (if k < 18053982003920905 then (if k < 18053980946956297 then 50823698 else 50332182) else (if k < 18295873486455368 then 566 else 180367985)))) else (if k < 18295942341984328 then (if k < 18295873620410441 then (if k < 18295873503232528 then (if k < 18295873502970385 then 16790077 else 4256326) else (if k < 18295873620410440 then 16790064 else 427831388)) else (if k < 18295873622507593 then (if k < 18295873620672592 then 176222836 else 29372976) else (if k < 18295942209864256 then 29372969 else 541239))) else (if k < 144115256795594753 then (if k < 18296423376486472 then (if k < 18296423244366400 then 295471 else 492086) else (if k < 18296423378321473 then 4440623 else 29409839)) else (if k < 144115256795594755 then (if k < 144115256795594754 then 566232133 else 62915885) else (if k < 144115256795594756 then 62915937 else 62915967))))) else (if k < 144115256795595328 then (if k < 144115256795594818 then (if k < 144115256795594769 then (if k < 144115256795594762 then (if k < 144115256795594761 then 264242249 else 62915670) else (if k < 144115256795594763 then 62915690 else 62916009)) else (if k < 144115256795594816 then (if k < 144115256795594770 then 246904 else 62916028) else (if k < 144115256795594817 then 62964810 else 62965124))) else (if k < 144115256795594826 then (if k < 144115256795594824 then (if k < 144115256795594819 then 62965166 else 62965192) else (if k < 144115256795594825 then 50578822 else 62916084)) else (if k < 144115256795594888 then (if k < 144115256795594833 then 62916063 else 247267) else (if k < 144115256795594889 then 541830 else 62965221)))) else (if k < 144115256795599432 then (if k < 144115256795595337 then (if k < 144115256795595330 then (if k < 144115256795595329 then 517 else 624) else (if k < 144115256795595336 then 568 else 259604)) else (if k < 144115256795599424 then (if k < 144115256795595400 then 62928428 else 542261) else (if k < 144115256795599425 then 625 else 626))) else (if k < 144115256795856906 then (if k < 144115256795856899 then (if k < 144115256795856898 then 629 else 264242480) else (if k < 144115256795856905 then 12584255 else 12584045)) else (if k < 144115256795856913 then (if k < 144115256795856912 then 12584258 else 264242483) else (if k < 144115256795856961 then 12584274 else 12633396))))))

private def routeCodePart37 (k : ℕ) : ℕ :=
  (if k < 144115256797692481 then (if k < 144115256797429827 then (if k < 144115256797429761 then (if k < 144115256795857032 then (if k < 144115256795856969 then (if k < 144115256795856968 then 12633416 else 12584250) else (if k < 144115256795856976 then 12584280 else 247162)) else (if k < 144115256795857473 then (if k < 144115256795857472 then 12633467 else 12829207) else (if k < 144115256795857480 then 572 else 12584450))) else (if k < 144115256797429770 then (if k < 144115256797429763 then (if k < 144115256797429762 then 251905097 else 62915672) else (if k < 144115256797429764 then 62915696 else 12584321)) else (if k < 144115256797429825 then (if k < 144115256797429771 then 62915704 else 12584378) else (if k < 144115256797429826 then 62915974 else 62916016)))) else (if k < 144115256797691913 then (if k < 144115256797430338 then (if k < 144115256797429890 then (if k < 144115256797429889 then 12584406 else 63210630) else (if k < 144115256797430337 then 12633560 else 62928404)) else (if k < 144115256797691906 then (if k < 144115256797434433 then 12596808 else 281031285) else (if k < 144115256797691907 then 264242285 else 12584292))) else (if k < 144115256797691977 then (if k < 144115256797691969 then (if k < 144115256797691914 then 1145 else 12584333) else (if k < 144115256797691970 then 12584328 else 12584336)) else (if k < 144115256797692033 then (if k < 144115256797692032 then 12830107 else 251659404) else (if k < 144115256797692480 then 12633502 else 13831))))) else (if k < 144115256812110346 then (if k < 144115256812109827 then (if k < 144115256799526915 then (if k < 144115256797696576 then (if k < 144115256797692544 then 12596757 else 296451) else (if k < 144115256799526914 then 643 else 251905331)) else (if k < 144115256812109825 then (if k < 144115256799526978 then 12584295 else 12584314) else (if k < 144115256812109826 then 515949642 else 62915886))) else (if k < 144115256812109842 then (if k < 144115256812109834 then (if k < 144115256812109833 then 62915938 else 12830085) else (if k < 144115256812109835 then 12584367 else 12584394)) else (if k < 144115256812110337 then (if k < 144115256812109897 then 12830158 else 113493493) else (if k < 144115256812110345 then 98852 else 12842611)))) else (if k < 144115256812372040 then (if k < 144115256812371971 then (if k < 144115256812114441 then (if k < 144115256812114432 then 12596776 else 557854812) else (if k < 144115256812371970 then 4293177 else 264291636)) else (if k < 144115256812371978 then (if k < 144115256812371977 then 12633448 else 264242568) else (if k < 144115256812371985 then 12584340 else 247203))) else (if k < 144115256812372489 then (if k < 144115256812372482 then (if k < 144115256812372041 then 264537224 else 12633505) else (if k < 144115256812372488 then 552 else 12829192)) else (if k < 144115256812376584 then (if k < 144115256812372552 then 527 else 542225) else (if k < 144115256814206978 then 564 else 264242490))))))

private def routeCodePart38 (k : ℕ) : ℕ :=
  (if k < 144115257869337152 then (if k < 144115256929812553 then (if k < 144115256828887050 then (if k < 144115256814207489 then (if k < 144115256814207041 then (if k < 144115256814206986 then 12584301 else 12584355) else (if k < 144115256814207042 then 12878984 else 12633526)) else (if k < 144115256814207553 then (if k < 144115256814207490 then 520 else 538) else (if k < 144115256828887049 then 12879377 else 1164))) else (if k < 144115256929550409 then (if k < 144115256929550400 then (if k < 144115256828887561 then 12584373 else 1552) else (if k < 144115256929550401 then 868479051 else 12681764)) else (if k < 144115256929812545 then (if k < 144115256929550473 then 12830323 else 296490) else (if k < 144115256929812552 then 627 else 246280)))) else (if k < 144115256946327561 then (if k < 144115256931647554 then (if k < 144115256929816648 then (if k < 144115256929812616 then 12583439 else 509) else (if k < 144115256931647553 then 12583476 else 251916808)) else (if k < 144115256931651649 then (if k < 144115256931647617 then 12583450 else 251671037) else (if k < 144115256946327554 then 264254004 else 535))) else (if k < 144115256946331657 then (if k < 144115256946327625 then (if k < 144115256946327562 then 264500743 else 522) else (if k < 144115256946331649 then 531 else 640)) else (if k < 144115257869075009 then (if k < 144115257869075008 then 641 else 583020636) else (if k < 144115257869075017 then 79741556 else 281129529))))) else (if k < 144115325517168768 then (if k < 144115325515333648 then (if k < 144115258003292233 then (if k < 144115257871172161 then (if k < 144115257869337160 then 12829312 else 16777780) else (if k < 144115258003292225 then 268448308 else 29360768)) else (if k < 144115325515333634 then (if k < 144115258003324992 then 281031297 else 144) else (if k < 144115325515333641 then 50332993 else 1349))) else (if k < 144115325517168642 then (if k < 144115325515333704 then (if k < 144115325515333697 then 1351 else 50382156) else (if k < 144115325515334208 then 50333006 else 541246)) else (if k < 144115325517168705 then (if k < 144115325517168649 then 251659589 else 1363) else (if k < 144115325517168712 then 1369 else 50578803)))) else (if k < 144115325531849224 then (if k < 144115325531848706 then (if k < 144115325519003650 then (if k < 144115325517169216 then 251659638 else 1537) else (if k < 144115325519003713 then 251659591 else 1401)) else (if k < 144115325531848776 then (if k < 144115325531848713 then 251708748 else 251659609) else (if k < 144115325531849217 then 50552 else 12878378))) else (if k < 144115325533684225 then (if k < 144115325533683721 then (if k < 144115325533683714 then 13821 else 251659598) else (if k < 144115325533683777 then 503563635 else 251708792)) else (if k < 144115325548363785 then (if k < 144115325533684288 then 251659773 else 503562770) else (if k < 144115325548364296 then 1398 else 251707931))))))

private def routeCodePart39 (k : ℕ) : ℕ :=
  (if k < 144115737832194625 then (if k < 144115737831931971 then (if k < 144115737831931905 then (if k < 144115325665804290 then (if k < 144115325651124289 then (if k < 144115325649289288 then 295466 else 1533) else (if k < 144115325651128384 then 251672061 else 256344631)) else (if k < 144115326590648896 then (if k < 144115325665804297 then 295486 else 251659777) else (if k < 144115326722768968 then 252150327 else 276873783))) else (if k < 144115737831931914 then (if k < 144115737831931907 then (if k < 144115737831931906 then 767558729 else 113247320) else (if k < 144115737831931908 then 113247344 else 113247617)) else (if k < 144115737831931969 then (if k < 144115737831931915 then 113247352 else 100664762) else (if k < 144115737831931970 then 113247622 else 113247664)))) else (if k < 144115737832194057 then (if k < 144115737831932481 then (if k < 144115737831932033 then (if k < 144115737831931978 then 100664790 else 100664803) else (if k < 144115737831932034 then 113542278 else 113296856)) else (if k < 144115737832194050 then (if k < 144115737831932545 then 113260052 else 100959797) else (if k < 144115737832194051 then 1137 else 1348))) else (if k < 144115737832194121 then (if k < 144115737832194113 then (if k < 144115737832194058 then 1147 else 1350) else (if k < 144115737832194114 then 12584246 else 12584265)) else (if k < 144115737832194177 then (if k < 144115737832194176 then 12584305 else 251708557) else (if k < 144115737832194624 then 12633463 else 251916795))))) else (if k < 144115737848709130 then (if k < 144115737848446978 then (if k < 144115737833766916 then (if k < 144115737832198720 then (if k < 144115737832194688 then 12584444 else 251658756) else (if k < 144115737833766915 then 251671105 else 1150)) else (if k < 144115737834029059 then (if k < 144115737834029058 then 1476 else 251659387) else (if k < 144115737834029122 then 1382 else 12584337))) else (if k < 144115737848447042 then (if k < 144115737848446980 then (if k < 144115737848446979 then 12584245 else 12584297) else (if k < 144115737848446987 then 12584404 else 1490)) else (if k < 144115737848709122 then (if k < 144115737848447490 then 113296518 else 12596759) else (if k < 144115737848709123 then 264242486 else 12584298)))) else (if k < 144115737865224195 then (if k < 144115737848709634 then (if k < 144115737848709186 then (if k < 144115737848709185 then 12584343 else 12633225) else (if k < 144115737848709633 then 12633494 else 251916807)) else (if k < 144115737850544131 then (if k < 144115737848709697 then 12596746 else 251671053) else (if k < 144115737865224194 then 12584358 else 12633229))) else (if k < 144115737966149697 then (if k < 144115737965887554 then (if k < 144115737865224706 then 50622 else 503329284) else (if k < 144115737965887618 then 12584471 else 296510)) else (if k < 144115737966149761 then (if k < 144115737966149698 then 264499719 else 12584458) else (if k < 144115737966153793 then 251658753 else 264253997))))))

private def routeCodePart40 (k : ℕ) : ℕ :=
  (if k < 144119586122629129 then (if k < 144115806568185921 then (if k < 144115806551670849 then (if k < 144115738905674305 then (if k < 144115737982664770 then (if k < 144115737982664707 then 264253947 else 545) else (if k < 144115737982668802 then 503329281 else 251671113)) else (if k < 144115806551670786 then (if k < 144115738922189314 then 268448301 else 255865417) else (if k < 144115806551670793 then 301991237 else 301991251))) else (if k < 144115806553505794 then (if k < 144115806551670912 then (if k < 144115806551670856 then 50333017 else 247155) else (if k < 144115806551671360 then 301991286 else 50333185)) else (if k < 144115806568185858 then (if k < 144115806553505857 then 553649491 else 50333084) else (if k < 144115806568185865 then 503317849 else 251659676)))) else (if k < 144115806702141505 then (if k < 144115806584700930 then (if k < 144115806568186432 then (if k < 144115806568186369 then 301991327 else 13843) else (if k < 144115806570020866 then 503857686 else 251905395)) else (if k < 144115806685626433 then (if k < 144115806584701441 then 553649526 else 251953682) else (if k < 144115806702141442 then 1555 else 503330305))) else (if k < 144119586122629121 then (if k < 144116287588008001 then (if k < 144116287588007938 then 503611926 else 301991239) else (if k < 144116287604523010 then 50333049 else 503317881)) else (if k < 144119586122629123 then (if k < 144119586122629122 then 868222026 else 113247534) else (if k < 144119586122629124 then 113247586 else 113247686))))) else (if k < 144119586122891281 then (if k < 144119586122629641 then (if k < 144119586122629193 then (if k < 144119586122629131 then (if k < 144119586122629130 then 50333061 else 100664751) else (if k < 144119586122629138 then 100664778 else 50333134)) else (if k < 144119586122629632 then (if k < 144119586122629194 then 12584437 else 100713961) else (if k < 144119586122629633 then 63172683 else 12836))) else (if k < 144119586122891266 then (if k < 144119586122629705 then (if k < 144119586122629642 then 50345587 else 100677160) else (if k < 144119586122633728 then 50734 else 4206684)) else (if k < 144119586122891273 then (if k < 144119586122891267 then 12584248 else 12584267) else (if k < 144119586122891274 then 1337 else 1357)))) else (if k < 144119586122895880 then (if k < 144119586122891778 then (if k < 144119586122891337 then (if k < 144119586122891336 then 247154 else 13075596) else (if k < 144119586122891777 then 12584309 else 258626)) else (if k < 144119586122891785 then (if k < 144119586122891784 then 12867 else 251671031) else (if k < 144119586122891848 then 13816 else 13075984))) else (if k < 144119586124464194 then (if k < 144119586124464131 then (if k < 144119586124464130 then 251671101 else 100664629) else (if k < 144119586124464132 then 100664681 else 50333140)) else (if k < 144119586124464642 then (if k < 144119586124464195 then 62964870 else 12633563) else (if k < 144119586124726274 then 100677143 else 251659577))))))

private def routeCodePart41 (k : ℕ) : ℕ :=
  (if k < 144119587196371465 then (if k < 144119586256584705 then (if k < 144119586139144202 then (if k < 144119586124726785 then (if k < 144119586124726337 then (if k < 144119586124726282 then 1388 else 1427) else (if k < 144119586124726338 then 12633224 else 12633493)) else (if k < 144119586124726849 then (if k < 144119586124726786 then 251916806 else 13849) else (if k < 144119586126561283 then 12633617 else 1404))) else (if k < 144119586139406857 then (if k < 144119586139406345 then (if k < 144119586139144203 then 1158 else 1499) else (if k < 144119586139406346 then 1160 else 1429)) else (if k < 144119586141241347 then (if k < 144119586141241346 then 1553 else 264733836) else (if k < 144119586141241858 then 12584377 else 50691)))) else (if k < 144119586256846921 then (if k < 144119586256846850 then (if k < 144119586256584707 then (if k < 144119586256584706 then 314830923 else 111163) else (if k < 144119586256584778 then 111181 else 50730)) else (if k < 144119586256846857 then (if k < 144119586256846851 then 12866 else 12850) else (if k < 144119586256846858 then 251671046 else 12809))) else (if k < 144119586258681922 then (if k < 144119586258681858 then (if k < 144119586256850953 then 503329299 else 251671081) else (if k < 144119586258681859 then 251916791 else 12828)) else (if k < 144119586273361930 then (if k < 144119586258685954 then 503329277 else 251671088) else (if k < 144119587196109313 then 553648637 else 1073754204))))) else (if k < 144119654976323586 then (if k < 144119654844203073 then (if k < 144119654842368072 then (if k < 144119654842368002 then (if k < 144119587198206466 then 255865385 else 255865392) else (if k < 144119654842368009 then 302040396 else 301991257)) else (if k < 144119654844203010 then (if k < 144119654842368513 then 50382200 else 492074) else (if k < 144119654844203017 then 553649497 else 301991324))) else (if k < 144119654858883081 then (if k < 144119654844203584 then (if k < 144119654844203521 then 251659679 else 50345491) else (if k < 144119654846038018 then 503808534 else 553649529)) else (if k < 144119654860718082 then (if k < 144119654858883592 then 1439 else 503366158) else (if k < 144119654860718593 then 503367032 else 252150294)))) else (if k < 144120135878705217 then (if k < 144119654978162689 then (if k < 144119654978158594 then (if k < 144119654976323593 then 49706 else 553649683) else (if k < 144119654978158657 then 503330301 else 251904526)) else (if k < 144120135878705154 then (if k < 144119654992838665 then 268681775 else 503366166) else (if k < 144120135878705161 then 301991246 else 553895283))) else (if k < 144120135895220226 then (if k < 144120135878705728 then (if k < 144120135878705665 then 302040440 else 301991421) else (if k < 144120135880540162 then 503611922 else 302237043)) else (if k < 144120136012660738 then (if k < 144120135895220737 then 553698680 else 252199446) else (if k < 144120136012660801 then 553649661 else 251953686))))))

private def routeCodePart42 (k : ℕ) : ℕ :=
  (if k < 144150372466819138 then (if k < 144150372448473160 then (if k < 144150372448206913 then (if k < 144123984171237889 then (if k < 144123984169402888 then (if k < 144123984169402377 then 503857682 else 50333046) else (if k < 144123984171237378 then 503366171 else 503317878)) else (if k < 144123984305192962 then (if k < 144123984303357961 then 251904530 else 251658770) else (if k < 144150372448206912 then 251904539 else 50589771))) else (if k < 144150372448469057 then (if k < 144150372448206922 then (if k < 144150372448206921 then 12595748 else 50333299) else (if k < 144150372448206985 then 100664872 else 50628138)) else (if k < 144150372448469065 then (if k < 144150372448469064 then 12841538 else 264253943) else (if k < 144150372448469128 then 1528 else 542202)))) else (if k < 144150372464721924 then (if k < 144150372450304129 then (if k < 144150372450304065 then (if k < 144150372450041922 then 264254013 else 100664855) else (if k < 144150372450304066 then 264499718 else 1561)) else (if k < 144150372464721922 then (if k < 144150372464721921 then 296447 else 302248011) else (if k < 144150372464721923 then 62011 else 62029))) else (if k < 144150372464984074 then (if k < 144150372464726026 then (if k < 144150372464721931 then 62026 else 1586) else (if k < 144150372464984073 then 251720262 else 264253958)) else (if k < 144150372466819074 then (if k < 144150372464984137 then 12595721 else 50699) else (if k < 144150372466819075 then 264499703 else 12595740))))) else (if k < 144150442243260481 then (if k < 144150441169780801 then (if k < 144150373521948745 then (if k < 144150372481499146 then (if k < 144150372466823170 then 50687 else 264254000) else (if k < 144150373521686593 then 1530 else 1086337116)) else (if k < 144150441167945793 then (if k < 144150373523783746 then 276836905 else 276836912) else (if k < 144150441167945800 then 13074986 else 50333181))) else (if k < 144150441186295810 then (if k < 144150441184460802 then (if k < 144150441169784896 then 50333203 else 256344630) else (if k < 144150441184460809 then 554 else 553661971)) else (if k < 144150441200975881 then (if k < 144150441186295873 then 503318013 else 251904534) else (if k < 144150442241425480 then 251707922 else 276873775)))) else (if k < 144154770494980105 then (if k < 144150922220798017 then (if k < 144150922204287040 then (if k < 144150922204282945 then 251904559 else 302003709) else (if k < 144150922220797954 then 256393783 else 553661949)) else (if k < 144150923277762625 then (if k < 144150922237313026 then 251953678 else 251953691) else (if k < 144154770494980098 then 256148015 else 574))) else (if k < 144154770513330178 then (if k < 144154770496815169 then (if k < 144154770496815106 then 302003713 else 553661953) else (if k < 144154770511495177 then 503562774 else 503317014)) else (if k < 144396663069344266 then (if k < 144396663053091400 then 503808530 else 268448317) else (if k < 144396663071441410 then 255914566 else 268448304))))))

private def routeCodePart43 (k : ℕ) : ℕ :=
  (if k < 1152921573326848528 then (if k < 1152921573326585936 then (if k < 1152921573326585864 then (if k < 144396731906523208 then (if k < 144396663188881474 then (if k < 144396663187046473 then 1082142812 else 281031209) else (if k < 144396731774403136 then 281031216 else 252150326)) else (if k < 144397212808905280 then (if k < 144396731908358209 then 281068079 else 256098863) else (if k < 144397212942860353 then 252199479 else 251953711))) else (if k < 1152921573326585872 then (if k < 1152921573326585866 then (if k < 1152921573326585865 then 62915658 else 62915972) else (if k < 1152921573326585867 then 62916014 else 62916040)) else (if k < 1152921573326585874 then (if k < 1152921573326585873 then 63161653 else 113247666) else (if k < 1152921573326585881 then 62916044 else 63161810)))) else (if k < 1152921573326848009 then (if k < 1152921573326586384 then (if k < 1152921573326586376 then (if k < 1152921573326585937 then 492678 else 62916069) else (if k < 1152921573326586377 then 100712965 else 100663920)) else (if k < 1152921573326586448 then (if k < 1152921573326586385 then 113505815 else 62928444) else (if k < 1152921573326590472 then 493109 else 155189873))) else (if k < 1152921573326848024 then (if k < 1152921573326848016 then (if k < 1152921573326848010 then 12584244 else 12584264) else (if k < 1152921573326848017 then 12584251 else 12584283)) else (if k < 1152921573326848520 then (if k < 1152921573326848080 then 12830076 else 12584315) else (if k < 1152921573326848521 then 100909591 else 50332220))))) else (if k < 1152921573328683017 then (if k < 1152921573328420937 then (if k < 1152921573328420868 then (if k < 1152921573328420866 then (if k < 1152921573328420865 then 512 else 515900490) else (if k < 1152921573328420867 then 62965038 else 62965090)) else (if k < 1152921573328420874 then (if k < 1152921573328420873 then 12584390 else 113247621) else (if k < 1152921573328420875 then 62916015 else 62916042))) else (if k < 1152921573328421386 then (if k < 1152921573328421377 then (if k < 1152921573328420938 then 113542645 else 12584425) else (if k < 1152921573328421379 then 49700 else 49733)) else (if k < 1152921573328683010 then (if k < 1152921573328425472 then 62928424 else 507523164) else (if k < 1152921573328683011 then 264242484 else 12584296)))) else (if k < 1152921573328683592 then (if k < 1152921573328683081 then (if k < 1152921573328683025 then (if k < 1152921573328683018 then 264242570 else 12584338) else (if k < 1152921573328683080 then 12830099 else 264488072)) else (if k < 1152921573328683528 then (if k < 1152921573328683522 then 12584353 else 50332200) else (if k < 1152921573328683529 then 246278 else 550))) else (if k < 1152921573330518081 then (if k < 1152921573330518019 then (if k < 1152921573330518018 then 493073 else 264242491) else (if k < 1152921573330518026 then 12584302 else 12584306)) else (if k < 1152921573330518529 then (if k < 1152921573330518082 then 12878988 else 12633525) else (if k < 1152921573330518530 then 503 else 541))))))

private def routeCodePart44 (k : ℕ) : ℕ :=
  (if k < 1152921642048159753 then (if k < 1152921573460803664 then (if k < 1152921573345198601 then (if k < 1152921573343363089 then (if k < 1152921573343100945 then (if k < 1152921573330522625 then 12879376 else 573) else (if k < 1152921573343363088 then 63161478 else 251708556)) else (if k < 1152921573345198089 then (if k < 1152921573343363600 then 12584350 else 13075971) else (if k < 1152921573345198090 then 252150920 else 12584374))) else (if k < 1152921573460541521 then (if k < 1152921573460541449 then (if k < 1152921573460541448 then 12830225 else 818147403) else (if k < 1152921573460541457 then 100762148 else 63161922)) else (if k < 1152921573460803600 then (if k < 1152921573460803594 then 13076010 else 100663848) else (if k < 1152921573460803601 then 246263 else 504)))) else (if k < 1152921574400066056 then (if k < 1152921573462638602 then (if k < 1152921573462638594 then (if k < 1152921573460807696 then 50332157 else 560) else (if k < 1152921573462638601 then 100663831 else 518)) else (if k < 1152921573462642697 then (if k < 1152921573462638665 then 537 else 50332179) else (if k < 1152921573477318673 then 553 else 302002685))) else (if k < 1152921642046324745 then (if k < 1152921574400328200 then (if k < 1152921574400066057 then 671101020 else 167821940) else (if k < 1152921574534283273 then 100909696 else 155189888)) else (if k < 1152921642046325256 then (if k < 1152921642046324752 then 50333004 else 50333007) else (if k < 1152921642048159746 then 50872894 else 251659596))))) else (if k < 1152921642182119432 then (if k < 1152921642049995328 then (if k < 1152921642049994754 then (if k < 1152921642048159816 then (if k < 1152921642048159760 then 1372 else 301991284) else (if k < 1152921642048160264 then 1400 else 541183)) else (if k < 1152921642049994817 then (if k < 1152921642049994761 then 251659599 else 553649524) else (if k < 1152921642049995265 then 50550 else 295418))) else (if k < 1152921642064675336 then (if k < 1152921642062839824 then (if k < 1152921642049999360 then 302039579 else 541247) else (if k < 1152921642064674825 then 251708790 else 251659640)) else (if k < 1152921642180280336 then (if k < 1152921642180280329 then 553894418 else 50627114) else (if k < 1152921642182115337 then 541178 else 295423)))) else (if k < 1152922054362923018 then (if k < 1152922054362923010 then (if k < 1152921643253760016 then (if k < 1152921643121639944 then 255853099 else 251658795) else (if k < 1152922054362923009 then 295487 else 868271178)) else (if k < 1152922054362923012 then (if k < 1152922054362923011 then 113296686 else 113296738) else (if k < 1152922054362923017 then 113296838 else 62915973))) else (if k < 1152922054362923082 then (if k < 1152922054362923026 then (if k < 1152922054362923019 then 113247663 else 113247690) else (if k < 1152922054362923081 then 62916046 else 1525)) else (if k < 1152922054362923521 then (if k < 1152922054362923520 then 100664809 else 113504331) else (if k < 1152922054362923523 then 548 else 581))))))

private def routeCodePart45 (k : ℕ) : ℕ :=
  (if k < 1152922054365020737 then (if k < 1152922054363185672 then (if k < 1152922054363185155 then (if k < 1152922054362927617 then (if k < 1152922054362923593 then (if k < 1152922054362923530 then 62928499 else 113260072) else (if k < 1152922054362927616 then 12633646 else 92)) else (if k < 1152922054362960384 then (if k < 1152922054362927625 then 628 else 569) else (if k < 1152922054363185154 then 130 else 12633400))) else (if k < 1152922054363185224 then (if k < 1152922054363185162 then (if k < 1152922054363185161 then 12633419 else 12584249) else (if k < 1152922054363185169 then 12584269 else 12830066)) else (if k < 1152922054363185665 then (if k < 1152922054363185225 then 13124748 else 1397) else (if k < 1152922054363185666 then 50590274 else 579)))) else (if k < 1152922054364758530 then (if k < 1152922054364758019 then (if k < 1152922054363185736 then (if k < 1152922054363185673 then 251658743 else 12596728) else (if k < 1152922054364758018 then 13125136 else 113247541)) else (if k < 1152922054364758082 then (if k < 1152922054364758020 then 113247593 else 62916052) else (if k < 1152922054364758083 then 50381958 else 50651))) else (if k < 1152922054365020225 then (if k < 1152922054365020163 then (if k < 1152922054365020162 then 113260055 else 264242489) else (if k < 1152922054365020170 then 12584300 else 12584339)) else (if k < 1152922054365020673 then (if k < 1152922054365020226 then 50312 else 50581) else (if k < 1152922054365020674 then 251904518 else 12596761))))) else (if k < 1152922054497140746 then (if k < 1152922054381535746 then (if k < 1152922054379700234 then (if k < 1152922054379438090 then (if k < 1152922054366855171 then 50705 else 12584316) else (if k < 1152922054379700233 then 62915718 else 12584072)) else (if k < 1152922054381535234 then (if k < 1152922054379700745 then 12584341 else 12584465) else (if k < 1152922054381535235 then 264782988 else 1465))) else (if k < 1152922054496878666 then (if k < 1152922054496878594 then (if k < 1152922054496878593 then 12633603 else 365162571) else (if k < 1152922054496878595 then 50442811 else 50442829)) else (if k < 1152922054497140739 then (if k < 1152922054497140738 then 12633642 else 578) else (if k < 1152922054497140745 then 562 else 251658758)))) else (if k < 1152922055436403201 then (if k < 1152922054498975747 then (if k < 1152922054497177600 then (if k < 1152922054497140809 then 521 else 503317011) else (if k < 1152922054498975746 then 511950992 else 251904503)) else (if k < 1152922054498979842 then (if k < 1152922054498975810 then 540 else 503316989) else (if k < 1152922054513655818 then 251658800 else 553660925))) else (if k < 1152922123082661904 then (if k < 1152922123082661890 then (if k < 1152922055436665353 then 1124085852 else 255853097) else (if k < 1152922123082661897 then 301991244 else 50333020)) else (if k < 1152922123082662408 then (if k < 1152922123082661960 then 247156 else 50333048) else (if k < 1152922123084496898 then 492031 else 553649500))))))

private def routeCodePart46 (k : ℕ) : ℕ :=
  (if k < 1152925902653882385 then (if k < 1152922604118999105 then (if k < 1152922123101012481 then (if k < 1152922123086331906 then (if k < 1152922123084497409 then (if k < 1152922123084496961 then 50333088 else 50382239) else (if k < 1152922123084497472 then 541195 else 553697806)) else (if k < 1152922123099177480 then (if k < 1152922123099176969 then 1396 else 503367071) else (if k < 1152922123101011970 then 554140182 else 503317880))) else (if k < 1152922123218456577 then (if k < 1152922123218452482 then (if k < 1152922123216617481 then 302481942 else 49675) else (if k < 1152922123218452545 then 49663 else 553697814)) else (if k < 1152922604118999042 then (if k < 1152922123233132553 then 295473 else 302236174) else (if k < 1152922604118999049 then 301991247 else 553895284)))) else (if k < 1152922604252954689 then (if k < 1152922604120834050 then (if k < 1152922604118999616 then (if k < 1152922604118999553 then 50382198 else 246266) else (if k < 1152922604119003648 then 553697819 else 252199487)) else (if k < 1152922604135514625 then (if k < 1152922604135514114 then 50333044 else 503367030) else (if k < 1152922604252954626 then 302236178 else 506))) else (if k < 1152922605326434306 then (if k < 1152922604269469698 then (if k < 1152922604252958721 then 301990418 else 4194859) else (if k < 1152922605192479233 then 302236187 else 555)) else (if k < 1152925902653620242 then (if k < 1152925902653620241 then 251953727 else 113493126) else (if k < 1152925902653882384 then 113247704 else 264242317))))) else (if k < 1152925971377029633 then (if k < 1152925902657552387 then (if k < 1152925902655717385 then (if k < 1152925902655455242 then (if k < 1152925902653882896 then 1399 else 302002692) else (if k < 1152925902655455243 then 113247366 else 100664795)) else (if k < 1152925902655717897 then (if k < 1152925902655717386 then 1161 else 1430) else (if k < 1152925902657552386 then 302002701 else 1165))) else (if k < 1152925971373359120 then (if k < 1152925902787837969 then (if k < 1152925902657552898 then 1470 else 553660932) else (if k < 1152925902789672970 then 302002689 else 553660929)) else (if k < 1152925971375194632 then (if k < 1152925971375194121 then 302040438 else 302040479) else (if k < 1152925971377029122 then 554189334 else 553698678)))) else (if k < 1152956688979197960 then (if k < 1152926452411531266 then (if k < 1152926452409696265 then (if k < 1152925971509149705 then 302285330 else 553943574) else (if k < 1152926452409696776 then 301991288 else 553943570)) else (if k < 1152926452543651849 then (if k < 1152926452411531777 then 553649528 else 302531094) else (if k < 1152926452545486850 then 302285334 else 554189330))) else (if k < 1152956688979198033 then (if k < 1152956688979197969 then (if k < 1152956688979197961 then 258123 else 100676132) else (if k < 1152956688979197970 then 113493570 else 100677187)) else (if k < 1152956688979460106 then (if k < 1152956688979460105 then 50578986 else 100921922) else (if k < 1152956688979460112 then 113246787 else 12829177))))))

private def routeCodePart47 (k : ℕ) : ℕ :=
  (if k < 1152957238753624066 then (if k < 1152956757698936841 then (if k < 1152956688981295177 then (if k < 1152956688981032963 then (if k < 1152956688979464208 then (if k < 1152956688979460176 then 12798 else 493050) else (if k < 1152956688981032962 then 12868 else 12859)) else (if k < 1152956688981295113 then (if k < 1152956688981032964 then 12877 else 12874) else (if k < 1152956688981295114 then 12837 else 12839))) else (if k < 1152956688995975185 then (if k < 1152956688983130115 then (if k < 1152956688983130114 then 1547 else 12793) else (if k < 1152956688983130178 then 12832 else 50682)) else (if k < 1152956690052677641 then (if k < 1152956688997810186 then 247295 else 1535) else (if k < 1152956690052939793 then 1174417500 else 12851)))) else (if k < 1152956758772416528 then (if k < 1152956757702606850 then (if k < 1152956757700771849 then (if k < 1152956757698936848 then 50577962 else 492026) else (if k < 1152956757700775944 then 523 else 4686385)) else (if k < 1152956757702610945 then (if k < 1152956757702606913 then 49658 else 302039570) else (if k < 1152956757717286921 then 295467 else 302236182))) else (if k < 1152957238737108994 then (if k < 1152957238735273993 then (if k < 1152956758774251529 then 541227 else 4244017) else (if k < 1152957238735278088 then 246271 else 251953707)) else (if k < 1152957238737113089 then (if k < 1152957238737109057 then 511 else 553648662) else (if k < 1152957238751789065 then 256344625 else 553894422))))) else (if k < 9223372105574514760 then (if k < 1153203048307229185 then (if k < 1152961087029641218 then (if k < 1152957239810588674 then (if k < 1152957239808753673 then 554140178 else 561) else (if k < 1152961087027806217 then 252199467 else 302285326)) else (if k < 1153202979717775378 then (if k < 1153202979717775369 then 302285339 else 1170223196) else (if k < 1153203048305394184 then 62027 else 492081))) else (if k < 1153203529341731329 then (if k < 1153203048439349257 then (if k < 1153203048437514256 then 4489771 else 4735531) else (if k < 1153203529339896328 then 49713 else 256148011)) else (if k < 1153203529475686402 then (if k < 1153203529473851401 then 252150321 else 251707953) else (if k < 1153238163959840770 then 256393771 else 575)))) else (if k < 9223372105574776912 then (if k < 9223372105574514832 then (if k < 9223372105574514768 then (if k < 9223372105574514761 then 113295877 else 113246832) else (if k < 9223372105574514769 then 113493527 else 62916156)) else (if k < 9223372105574776904 then (if k < 9223372105574518856 then 63456830 else 176161393) else (if k < 9223372105574776905 then 113492503 else 62915132))) else (if k < 9223372105576611906 then (if k < 9223372105576349763 then (if k < 9223372105576349761 then 12583424 else 12632612) else (if k < 9223372105576349770 then 12632645 else 62916136)) else (if k < 9223372105576611913 then (if k < 9223372105576611912 then 62915112 else 12829190) else (if k < 9223372105576611976 then 12583462 else 13125119))))))

private def routeCodePart48 (k : ℕ) : ℕ :=
  (if k < 9223372174312603720 then (if k < 9223372105593126922 then (if k < 9223372105591033873 then (if k < 9223372105591029768 then (if k < 9223372105578446977 then (if k < 9223372105578446914 then 12583415 else 12583453) else (if k < 9223372105578451009 then 12879354 else 12583485)) else (if k < 9223372105591029777 then (if k < 9223372105591029769 then 805564491 else 113345060) else (if k < 9223372105591029778 then 63174210 else 12584515))) else (if k < 9223372105591291984 then (if k < 9223372105591291920 then (if k < 9223372105591291914 then 49734 else 113246760) else (if k < 9223372105591291921 then 12829175 else 12583416)) else (if k < 9223372105593126914 then (if k < 9223372105591296016 then 13075967 else 12583472) else (if k < 9223372105593126921 then 113246743 else 12583430)))) else (if k < 9223372174294253640 then (if k < 9223372106647994441 then (if k < 9223372105607806993 then (if k < 9223372105593126985 then 12583449 else 13125131) else (if k < 9223372106647994440 then 12830202 else 683683932)) else (if k < 9223372106648256592 then (if k < 9223372106648256584 then 180404852 else 113492608) else (if k < 9223372106650091593 then 25166384 else 25166377))) else (if k < 9223372174297927744 then (if k < 9223372174297923649 then (if k < 9223372174296088648 then 63455806 else 13124095) else (if k < 9223372174297923712 then 12878330 else 541214)) else (if k < 9223372174310768656 then (if k < 9223372174310768649 then 13124159 else 63210026) else (if k < 9223372174312603657 then 13124090 else 12878335))))) else (if k < 9223372586612949058 then (if k < 9223372586611114049 then (if k < 9223372586610851905 then (if k < 9223372175369568328 then (if k < 9223372174327283728 then 251658764 else 295454) else (if k < 9223372586610851904 then 264241707 else 100921419)) else (if k < 9223372586610851914 then (if k < 9223372586610851913 then 62927396 else 62916211) else (if k < 9223372586610851977 then 113247784 else 63211050))) else (if k < 9223372586611114120 then (if k < 9223372586611114056 then (if k < 9223372586611114050 then 63173186 else 12583491) else (if k < 9223372586611114057 then 264241655 else 12584440)) else (if k < 9223372586612686914 then (if k < 9223372586611118152 then 13125114 else 264241725) else (if k < 9223372586612949057 then 113247767 else 264487430)))) else (if k < 9223372586627629065 then (if k < 9223372586627366915 then (if k < 9223372586627366913 then (if k < 9223372586612949121 then 12584473 else 12879359) else (if k < 9223372586627366914 then 352579659 else 63025723)) else (if k < 9223372586627371018 then (if k < 9223372586627366923 then 63025741 else 12584498) else (if k < 9223372586627629059 then 251707974 else 12583474))) else (if k < 9223372586629464066 then (if k < 9223372586627629129 then (if k < 9223372586627629066 then 264241670 else 12583433) else (if k < 9223372586627665920 then 12633611 else 541311120)) else (if k < 9223372586629464130 then (if k < 9223372586629464067 then 264487415 else 12583452) else (if k < 9223372586629468162 then 12633599 else 264241712))))))

private def routeCodePart49 (k : ℕ) : ℕ :=
  (if k < 9223376434903384067 then (if k < 9223373136383443009 then (if k < 9223372655347105864 then (if k < 9223372655330590792 then (if k < 9223372587684593737 then (if k < 9223372587684331585 then 12584442 else 1136668764) else (if k < 9223372587686428738 then 276824617 else 276824624)) else (if k < 9223372655332425856 then (if k < 9223372655332425793 then 13074943 else 13124107) else (if k < 9223372655347105801 then 503857676 else 12632587))) else (if k < 9223373136366927937 then (if k < 9223372655348940865 then (if k < 9223372655348940802 then 251953688 else 12632575) else (if k < 9223372655363620873 then 295448 else 50381324)) else (if k < 9223373136366932032 then (if k < 9223373136366928000 then 12829178 else 252199454) else (if k < 9223373136383442946 then 264782399 else 12583418)))) else (if k < 9223376434901553169 then (if k < 9223376434901549065 then (if k < 9223373137440407617 then (if k < 9223373136399958018 then 524 else 49694) else (if k < 9223376434901549064 then 12583467 else 12841035)) else (if k < 9223376434901549074 then (if k < 9223376434901549073 then 113259044 else 113505858) else (if k < 9223376434901549137 then 100664899 else 63161898))) else (if k < 9223376434901811217 then (if k < 9223376434901811210 then (if k < 9223376434901811209 then 582 else 113504834) else (if k < 9223376434901811216 then 100663875 else 246265)) else (if k < 9223376434903384065 then (if k < 9223376434901815312 then 510 else 580) else (if k < 9223376434903384066 then 75 else 571))))) else (if k < 9223376435977125898 then (if k < 9223376434905481218 then (if k < 9223376434903646217 then (if k < 9223376434903388161 then (if k < 9223376434903384068 then 589 else 586) else (if k < 9223376434903420929 then 754974812 else 754974850)) else (if k < 9223376434903646281 then (if k < 9223376434903646218 then 549 else 551) else (if k < 9223376434903683072 then 12584459 else 704888976))) else (if k < 9223376434918326289 then (if k < 9223376434905481282 then (if k < 9223376434905481219 then 505 else 544) else (if k < 9223376434905485314 then 12633594 else 251658820)) else (if k < 9223376435975028745 then (if k < 9223376434920161290 then 12830207 else 12584447) else (if k < 9223376435975290897 then 1187000412 else 563)))) else (if k < 9223376503639638025 then (if k < 9223376503624957954 then (if k < 9223376503623122953 then (if k < 9223376503621287945 then 251658803 else 63160874) else (if k < 9223376503623123016 then 12583435 else 302285336)) else (if k < 9223376503624962049 then (if k < 9223376503624958017 then 12632570 else 49676) else (if k < 9223376503637803024 then 25215531 else 554189324))) else (if k < 9223376984659460161 then (if k < 9223376984657625160 then (if k < 9223376984657625097 then 50627096 else 12829183) else (if k < 9223376984659460098 then 302285324 else 12583423)) else (if k < 9223376984675975170 then (if k < 9223376984674140169 then 50332184 else 536) else (if k < 9223380832948322320 then 302531084 else 553943582))))))

private def routeCodePart50 (k : ℕ) : ℕ :=
  (if k < 73786980693019197457 then (if k < 73786976363692163152 then (if k < 9223654061589659713 then (if k < 9223653511848263698 then (if k < 9223653511832010832 then (if k < 9223380832951992322 then 50332172 else 542) else (if k < 9223653511835680834 then 29360708 else 281018948)) else (if k < 9223653580555157569 then (if k < 9223653580553322568 then 12875 else 13074993) else (if k < 9223654061587824712 then 12632619 else 264290859))) else (if k < 73786976363574460945 then (if k < 73786976363557945928 then (if k < 9223657909882191874 then 264733233 else 12583487) else (if k < 73786976363561878081 then 180355697 else 16777789)) else (if k < 73786976363691901000 then (if k < 73786976363574723088 then 4244038 else 16777776) else (if k < 73786976363691901001 then 679489628 else 176210548)))) else (if k < 73786976844728500297 then (if k < 73786976844594545224 then (if k < 73786976432281354816 then (if k < 73786976363693998153 then 29360688 else 29360681) else (if k < 73786976432413474888 then 17318463 else 268436011)) else (if k < 73786976844612895234 then (if k < 73786976844610798090 then 268436029 else 255902278) else (if k < 73786976844728238145 then 268436016 else 1132474460))) else (if k < 73786980692885242384 then (if k < 73786977394350359104 then (if k < 73786976844730335298 then 281018921 else 281018928) else (if k < 73786977394484314177 then 268976703 else 16777771)) else (if k < 73786980692888912386 then (if k < 73786980692886815233 then 4194884 else 759169116) else (if k < 73786980693018935305 then 255853124 else 1182806108))))) else (if k < 4722384497336874434577 then (if k < 73787011547933966401 then (if k < 73787011479214489666 then (if k < 73787011479210819664 then (if k < 73786980693021032458 then 4194867 else 255853107) else (if k < 73787011479212392513 then 25166404 else 780140636)) else (if k < 73787011479227072530 then (if k < 73787011479227072521 then 276824644 else 905969756) else (if k < 73787011547932131400 then 587 else 17269297))) else (if k < 4722384497336874434561 then (if k < 73787012028968468545 then (if k < 73787012028966633544 then 16826923 else 268485163) else (if k < 73787015877261000706 then 268927537 else 16777791)) else (if k < 4722384497336874434563 then (if k < 4722384497336874434562 then 1104 else 1123) else (if k < 4722384497336874434576 then 1628 else 1633)))) else (if k < 4722384497336876269578 then (if k < 4722384497336874696720 then (if k < 4722384497336874696706 then (if k < 4722384497336874434584 then 1616 else 1638) else (if k < 4722384497336874696713 then 1376 else 1448)) else (if k < 4722384497336876269576 then (if k < 4722384497336874696776 then 1472 else 50668) else (if k < 4722384497336876269577 then 1113 else 1134))) else (if k < 4722384497336876531728 then (if k < 4722384497336876531714 then (if k < 4722384497336876269585 then 1614 else 1626) else (if k < 4722384497336876531721 then 251659688 else 1452)) else (if k < 4722384497336876531784 then (if k < 4722384497336876531777 then 1475 else 50654) else (if k < 4722384497336878366722 then 1517 else 251659712))))))

private def routeCodePart51 (k : ℕ) : ℕ :=
  (if k < 4722384497817929383938 then (if k < 4722384497817911033872 then (if k < 4722384497336893046786 then (if k < 4722384497336878367296 then (if k < 4722384497336878366792 then (if k < 4722384497336878366785 then 251659715 else 1506) else (if k < 4722384497336878366848 then 247279 else 50678)) else (if k < 4722384497336891211785 then (if k < 4722384497336890949712 then 13889 else 1661) else (if k < 4722384497336891211792 then 251708894 else 251659746))) else (if k < 4722384497336907726864 then (if k < 4722384497336893046800 then (if k < 4722384497336893046793 then 251708908 else 251659757) else (if k < 4722384497336893046856 then 251905519 else 1522)) else (if k < 4722384497817911033858 then (if k < 4722384497337025167376 then 1526 else 251672129) else (if k < 4722384497817911033865 then 4195712 else 1450)))) else (if k < 4722384497817912868873 then (if k < 4722384497817912606723 then (if k < 4722384497817911033928 then (if k < 4722384497817911033921 then 1473 else 50633) else (if k < 4722384497817912606722 then 1512 else 1138)) else (if k < 4722384497817912606730 then (if k < 4722384497817912606729 then 1655 else 67110012) else (if k < 4722384497817912868866 then 1624 else 251659690))) else (if k < 4722384497817927548930 then (if k < 4722384497817912868992 then (if k < 4722384497817912868929 then 1469 else 1504) else (if k < 4722384497817914703874 then 251659750 else 251659713)) else (if k < 4722384497817927549000 then (if k < 4722384497817927548937 then 251708873 else 251659744) else (if k < 4722384497817927549441 then 50672 else 112185))))) else (if k < 4722384532452560338960 then (if k < 4722384501666203566152 then (if k < 4722384501666201731088 then (if k < 4722384497817944064009 then (if k < 4722384497817929384001 then 251659752 else 251708912) else (if k < 4722384497818044989505 then 1510 else 251770425)) else (if k < 4722384501666203566089 then (if k < 4722384501666203304009 then 1485 else 1620) else (if k < 4722384501666203566096 then 4195792 else 251905491))) else (if k < 4722384501666217984017 then (if k < 4722384501666205401097 then (if k < 4722384501666205401090 then 1520 else 251659725) else (if k < 4722384501666205401601 then 247251 else 13885)) else (if k < 4722384501666335686672 then (if k < 4722384501666218246160 then 1622 else 251708902) else (if k < 4722384532452530978944 then 251672125 else 542271)))) else (if k < 4722510598126442905665 then (if k < 4722510598126441070657 then (if k < 4722510598126441070601 then (if k < 4722510598126441070594 then 252200511 else 12584320) else (if k < 4722510598126441070608 then 12584362 else 12584385)) else (if k < 4722510598126442905602 then (if k < 4722510598126441070664 then 12633545 else 12584424) else (if k < 4722510598126442905609 then 264242602 else 12584381))) else (if k < 4722510598126444740610 then (if k < 4722510598126442905728 then (if k < 4722510598126442905672 then 12584416 else 4441575) else (if k < 4722510598126442906176 then 264242662 else 12596781)) else (if k < 4722510598126457585666 then (if k < 4722510598126444740673 then 264242625 else 12584420) else (if k < 4722510598126457585673 then 264291785 else 264242656))))))

private def routeCodePart52 (k : ℕ) : ℕ :=
  (if k < 4722510602455769940481 then (if k < 4722510598607477407809 then (if k < 4722510598126474101256 then (if k < 4722510598126459420681 then (if k < 4722510598126457586184 then (if k < 4722510598126457585736 then 264242660 else 12633584) else (if k < 4722510598126459420674 then 12596788 else 264242664)) else (if k < 4722510598126459421185 then (if k < 4722510598126459420737 then 256099815 else 264291824) else (if k < 4722510598126474100745 then 264242740 else 12584422))) else (if k < 4722510598126591541257 then (if k < 4722510598126576861249 then (if k < 4722510598126575026248 then 4687415 else 12584500) else (if k < 4722510598126576861312 then 264255028 else 256345655)) else (if k < 4722510598607477407746 then (if k < 4722510598607477145609 then 264255021 else 1148) else (if k < 4722510598607477407753 then 1410 else 1467)))) else (if k < 4722510598607510437890 then (if k < 4722510598607478980611 then (if k < 4722510598607477408320 then (if k < 4722510598607477407872 then 1495 else 50649) else (if k < 4722510598607478980610 then 13897 else 1151)) else (if k < 4722510598607493922818 then (if k < 4722510598607479242754 then 1656 else 251659707) else (if k < 4722510598607493922881 then 251659735 else 50650))) else (if k < 4722510602455768105480 then (if k < 4722510602455768104969 then (if k < 4722510598607627878402 then 251708889 else 251672137) else (if k < 4722510602455768104976 then 1483 else 4441551)) else (if k < 4722510602455769939970 then (if k < 4722510602455769677889 then 13872 else 25216138) else (if k < 4722510602455769939977 then 251659723 else 4195793))))) else (if k < 4723519404442973896713 then (if k < 4722510602455903899649 then (if k < 4722510602455784620041 then (if k < 4722510602455784357897 then (if k < 4722510602455771774978 then 13865 else 256099791) else (if k < 4722510602455784357898 then 4195466 else 1618)) else (if k < 4722510602455902064648 then (if k < 4722510602455902060553 then 1514 else 251672105) else (if k < 4722510602455903895554 then 251683386 else 251672112))) else (if k < 4722510633242126712841 then (if k < 4722510602456843420161 then (if k < 4722510602456841585160 then 29242 else 275002) else (if k < 4722510633242095517824 then 251929146 else 251905579)) else (if k < 4723519404442972061712 then (if k < 4723519404442972061705 then 247339 else 12584393) else (if k < 4723519404442973896706 then 12584397 else 264242633)))) else (if k < 4723519404442988576784 then (if k < 4723519404442975731721 then (if k < 4723519404442973896776 then (if k < 4723519404442973896720 then 12584400 else 264488403) else (if k < 4723519404442975731714 then 12584432 else 264242637)) else (if k < 4723519404442975732225 then (if k < 4723519404442975731777 then 12830163 else 12633574) else (if k < 4723519404442975732288 then 12596797 else 4736567))) else (if k < 4723519404443107852360 then (if k < 4723519404442990412296 then (if k < 4723519404442990411785 then 264291814 else 264242672) else (if k < 4723519404443106017296 then 4687414 else 264255037)) else (if k < 4723519404924008398850 then (if k < 4723519404443122532368 then 256345654 else 256394807) else (if k < 4723519404924008398857 then 1479 else 12584395))))))

private def routeCodePart53 (k : ℕ) : ℕ :=
  (if k < 4796153494348872286216 then (if k < 4723519439558643023881 then (if k < 4723519404924144189442 then (if k < 4723519404924010233921 then (if k < 4723519404924008399368 then (if k < 4723519404924008399361 then 1515 else 63046) else (if k < 4723519404924010233858 then 12596784 else 264242635)) else (if k < 4723519404924026748930 then (if k < 4723519404924024913929 then 50666 else 251708906) else (if k < 4723519404924142354434 then 251659755 else 251721286))) else (if k < 4723519408772300931081 then (if k < 4723519408772299096080 then (if k < 4723519404924144193537 then 264255024 else 16954) else (if k < 4723519408772300668937 then 1497 else 150996106)) else (if k < 4723519439558628343873 then (if k < 4723519439558626508872 then 1498 else 4687409) else (if k < 4723519439558641188880 then 296491 else 251954731)))) else (if k < 4731589855456274677762 then (if k < 4731589854975253020688 then (if k < 4731589854975223660672 then (if k < 4731589854975223660609 then 256345649 else 12584509) else (if k < 4731589854975236505616 then 13125183 else 264242749)) else (if k < 4731589855456256327752 then (if k < 4731589855456256327745 then 264783423 else 50758) else (if k < 4731589855456272842754 then 12584496 else 251708998))) else (if k < 4731589859304550699009 then (if k < 4731589859304548634624 then (if k < 4731589859304547024912 then 264242736 else 1604) else (if k < 4731589859304550694914 then 65681 else 251659844)) else (if k < 4796153463562534126081 then (if k < 4731589859305620504592 then 16967 else 262727) else (if k < 4796153463562664411152 then 4211271 else 4457031))))) else (if k < 37778949877424407707664 then (if k < 37778949877424393027649 then (if k < 37778949877424391192641 then (if k < 37778949877424391192585 then (if k < 37778949877424391192578 then 311389 else 16778624) else (if k < 37778949877424391192592 then 16778666 else 16778689)) else (if k < 37778949877424393027586 then (if k < 37778949877424391192648 then 16827849 else 16778728) else (if k < 37778949877424393027593 then 268436906 else 16778685))) else (if k < 37778949877424394862594 then (if k < 37778949877424393027712 then (if k < 37778949877424393027656 then 16778720 else 247271) else (if k < 37778949877424393028160 then 268436966 else 16791085)) else (if k < 37778949877424407707650 then (if k < 37778949877424394862657 then 268436929 else 16778724) else (if k < 37778949877424407707657 then 268486089 else 268436960)))) else (if k < 37778949877424424223240 then (if k < 37778949877424409542665 then (if k < 37778949877424407708168 then (if k < 37778949877424407707720 then 268436964 else 16827888) else (if k < 37778949877424409542658 then 16791092 else 268436968)) else (if k < 37778949877424409543169 then (if k < 37778949877424409542721 then 251905511 else 268486128) else (if k < 37778949877424424222729 then 268437044 else 16778726))) else (if k < 37778949877424541663241 then (if k < 37778949877424526983233 then (if k < 37778949877424525148232 then 493111 else 16778804) else (if k < 37778949877424526983296 then 268449332 else 252151351)) else (if k < 37778949877905427529737 then (if k < 37778949877905427529730 then 268449325 else 4195714) else (if k < 37778949877905427529793 then 4195771 else 4195799))))))

private def routeCodePart54 (k : ℕ) : ℕ :=
  (if k < 37779075978213974081601 then (if k < 37778949881753852186632 then (if k < 37778949881753718226960 then (if k < 37778949877905444044865 then (if k < 37778949877905429364738 then (if k < 37778949877905427530304 then 4244953 else 4208201) else (if k < 37778949877905444044802 then 255854011 else 255854039)) else (if k < 37778949877905578000386 then (if k < 37778949877905460559874 then 4244954 else 255903193) else (if k < 37778949881753718226953 then 255866441 else 4195787))) else (if k < 37778949881753720062465 then (if k < 37778949881753720061954 then (if k < 37778949881753718227464 then 247247 else 4208176) else (if k < 37778949881753720061961 then 255854027 else 4441553)) else (if k < 37778949881753734479881 then (if k < 37778949881753721896962 then 4208169 else 251905487) else (if k < 37778949881753852182537 then 1162 else 255866409)))) else (if k < 37779075978213957566473 then (if k < 37778949881754793542145 then (if k < 37778949881753854021633 then (if k < 37778949881753854017538 then 251687482 else 255866416) else (if k < 37778949881754791707144 then 25146 else 270906)) else (if k < 37778949912540076834825 then (if k < 37778949912540045639808 then 251933242 else 251659819) else (if k < 37779075978213957566466 then 1579 else 29361538))) else (if k < 37779075978213959401474 then (if k < 37779075978213957566536 then (if k < 37779075978213957566529 then 25167291 else 25167319) else (if k < 37779075978213957566592 then 247268 else 25216473)) else (if k < 37779075978213974081538 then (if k < 37779075978213959401537 then 276825531 else 25167335) else (if k < 37779075978213974081545 then 276825559 else 276825575))))) else (if k < 37780084784530488558088 then (if k < 37779075982543286435842 then (if k < 37779075978214091522176 then (if k < 37779075978213990596610 then (if k < 37779075978213975916546 then 29410778 else 251905508) else (if k < 37779075978213990597121 then 276874713 else 25216567)) else (if k < 37779075982543284600834 then (if k < 37779075978694993903618 then 276874807 else 1477) else (if k < 37779075982543284600841 then 4195797 else 1491))) else (if k < 37780084784530488557570 then (if k < 37779076013329610178688 then (if k < 37779075982543300853762 then 251659731 else 67110030) else (if k < 37779076013329643208706 then 296511 else 251954751)) else (if k < 37780084784530488557584 then (if k < 37780084784530488557577 then 29361607 else 25167307) else (if k < 37780084784530488557640 then 12830159 else 25216491)))) else (if k < 37780084784530505073160 then (if k < 37780084784530490393089 then (if k < 37780084784530490392585 then (if k < 37780084784530490392578 then 25179696 else 276825547) else (if k < 37780084784530490392641 then 12584401 else 29410794)) else (if k < 37780084784530492227586 then (if k < 37780084784530490393152 then 25179689 else 4490799) else (if k < 37780084784530505072649 then 264488399 else 281069034))) else (if k < 37780084784530622513224 then (if k < 37780084784530506908161 then (if k < 37780084784530506907650 then 247343 else 276874731) else (if k < 37780084784530622513161 then 25216559 else 276837929)) else (if k < 37780084784530624348225 then (if k < 37780084784530624348162 then 276874799 else 276837936) else (if k < 37780084784530639028233 then 251905583 else 256149039))))))

private def routeCodePart55 (k : ℕ) : ℕ :=
  (if k < 302231472918124539674640 then (if k < 37788155239392063524872 then (if k < 37780084819646159519746 then (if k < 37780084788859817164802 then (if k < 37780084785011541409794 then (if k < 37780084785011524894785 then 12584405 else 4244956) else (if k < 37780084788859815591945 then 255903196 else 1500)) else (if k < 37780084819646143004737 then (if k < 37780084819646141169736 then 1166 else 542251) else (if k < 37780084819646157684745 then 4245041 else 255903281))) else (if k < 37788155235062753001481 then (if k < 37788155235062738321473 then (if k < 37788155235062736486472 then 252200491 else 25167408) else (if k < 37788155235062738321536 then 25167401 else 264242731)) else (if k < 37788155235062769516553 then (if k < 37788155235062754836482 then 276825641 else 276825648) else (if k < 37788155239392063520777 then 12584491 else 1587)))) else (if k < 302231472918124524994569 then (if k < 37852718843650182742018 then (if k < 37788155239393138835458 then (if k < 37788155239392065355778 then 251675207 else 251659827) else (if k < 37852718843650046951944 then 251920967 else 255869511)) else (if k < 302231472918124523159568 then (if k < 302231472918124523159561 then 256115271 else 16778697) else (if k < 302231472918124524994562 then 16778701 else 268436937))) else (if k < 302231472918124526829577 then (if k < 302231472918124524994632 then (if k < 302231472918124524994576 then 16778704 else 268682707) else (if k < 302231472918124526829570 then 16778736 else 268436941)) else (if k < 302231472918124526830081 then (if k < 302231472918124526829633 then 17024467 else 16827878) else (if k < 302231472918124526830144 then 16791101 else 542263))))) else (if k < 302231472918605695287298 then (if k < 302231472918605559496776 then (if k < 302231472918124658950216 then (if k < 302231472918124541510152 then (if k < 302231472918124541509641 then 268486118 else 268436976) else (if k < 302231472918124657115152 then 493110 else 268449341)) else (if k < 302231472918605559496706 then (if k < 302231472918124673630224 then 252151350 else 252200503) else (if k < 302231472918605559496713 then 4195783 else 16778699))) else (if k < 302231472918605561331777 then (if k < 302231472918605559497224 then (if k < 302231472918605559497217 then 4195819 else 4257350) else (if k < 302231472918605561331714 then 16791088 else 268436939)) else (if k < 302231472918605577846786 then (if k < 302231472918605576011785 then 4244970 else 255903210) else (if k < 302231472918605693452290 then 255854059 else 255915590)))) else (if k < 302231599018914089533512 then (if k < 302231472953240194121737 then (if k < 302231472953240179441729 then (if k < 302231472953240177606728 then 268449328 else 493105) else (if k < 302231472953240192286736 then 4490795 else 256149035)) else (if k < 302231599018914089533449 then (if k < 302231599018914089533442 then 252151345 else 29410759) else (if k < 302231599018914089533456 then 29361611 else 17024463))) else (if k < 302231599018914091368513 then (if k < 302231599018914091368450 then (if k < 302231599018914089533960 then 25167339 else 29374000) else (if k < 302231599018914091368457 then 281019851 else 16778705)) else (if k < 302231599018914091369024 then (if k < 302231599018914091368961 then 25216490 else 29373993) else (if k < 302231599018914093203458 then 296495 else 268682703))))))

private def routeCodePart56 (k : ℕ) : ℕ :=
  (if k < 2417851657243725595410448 then (if k < 302231599054029760495618 then (if k < 302231599018914225328129 then (if k < 302231599018914223489033 then (if k < 302231599018914107883522 then (if k < 302231599018914106049032 then 276874730 else 4441647) else (if k < 302231599018914107884033 then 276825579 else 29410863)) else (if k < 302231599018914225324034 then (if k < 302231599018914223489096 then 281032233 else 281069103) else (if k < 302231599018914225324097 then 281032240 else 256099887))) else (if k < 302231599019395142385666 then (if k < 302231599019395125870594 then (if k < 302231599018914240004105 then 570 else 251954735) else (if k < 302231599019395125870657 then 16778709 else 50652)) else (if k < 302231599054029743980609 then (if k < 302231599054029742145608 then 251708892 else 4736555) else (if k < 302231599054029758660617 then 50737 else 251708977)))) else (if k < 302240678275762872123394 then (if k < 302232607825711656861705 then (if k < 302232607825230622359561 then (if k < 302232607825230620524560 then 256394795 else 25167321) else (if k < 302232607825230624194562 then 29361626 else 276825561)) else (if k < 302240678275762868453392 then (if k < 302232607825711658696706 then 25167324 else 276825564) else (if k < 302240678275762870288456 then 25179716 else 13076017))) else (if k < 302240678276243904790530 then (if k < 302240678275762884968464 then (if k < 302240678275762872123457 then 276837956 else 12633643) else (if k < 302240678275762886803465 then 264291883 else 264734257)) else (if k < 2417851657243725582565441 then (if k < 302305241915136508166146 then 4195915 else 16972) else (if k < 2417851657243725582565504 then 16778813 else 17319487))))) else (if k < 2417851783348844472303625 then (if k < 2417851657248054909603841 then (if k < 2417851657244206631747586 then (if k < 2417851657244206615232577 then (if k < 2417851657243725611925520 then 268437053 else 268977727) else (if k < 2417851657244206615232584 then 4245062 else 16778800)) else (if k < 2417851657248054905929744 then (if k < 2417851657244206633582594 then 255903302 else 268437040) else (if k < 2417851657248054909599746 then 4195908 else 255854148))) else (if k < 2417851783344515147104384 then (if k < 2417851783344515145269320 then (if k < 2417851657248055979409424 then 12871 else 258631) else (if k < 2417851783344515147104321 then 29361712 else 29361705)) else (if k < 2417851783344515163619330 then (if k < 2417851783344515161784329 then 268437035 else 281019945) else (if k < 2417851783344515178299401 then 281019952 else 16778795)))) else (if k < 2417852792150831679934465 then (if k < 2417852792150831676260368 then (if k < 2417851783348844474138626 then (if k < 2417851783348844472307720 then 4195891 else 251671111) else (if k < 2417851783348845547618306 then 255854131 else 251916871)) else (if k < 2417852792150831679930370 then (if k < 2417852792150831678095432 then 25167428 else 17270321) else (if k < 2417852792150831679930433 then 276825668 else 16827947))) else (if k < 2417852792151312712597506 then (if k < 2417852792150831694610441 then (if k < 2417852792150831692775440 then 583 else 268486187) else (if k < 2417852792151312712372224 then 268928561 else 145)) else (if k < 2417925426209951238324226 then (if k < 2417925426209951234654224 then 4208203 else 251662924) else (if k < 19342813131852863355486721 then 4684 else 4207175))))))

private def routeCodePart57 (k : ℕ) : ℕ :=
  (if k < 1237944761669877611775393801 then (if k < 154742514134048969265778689 then (if k < 19342822337210501697110032 then (if k < 19342813257953652918190600 then 4452935 else (if k < 19342813257953653053980674 then 255865415 else 256111175)) else (if k < 19342822337210501698715649 then (if k < 19342822337210501698682881 then 255857228 else 93) else (if k < 19342822337210501700780034 then 1006633105 else 588))) else (if k < 1237944761669877611773558785 then (if k < 154742578697684013574783041 then (if k < 154742578697653227249205761 then 1008730257 else 1015021713) else (if k < 154742578697684013589463049 then 1044381841 else 1207959697)) else (if k < 1237944761669877611773558800 then (if k < 1237944761669877611773558786 then 1124 else 1629) else (if k < 1237944761669877611775393800 then 1617 else 1139)))) else (if k < 1237977819370169134716289025 then (if k < 1237944761669881941102428232 then (if k < 1237944761669877611775393808 then 1615 else (if k < 1237944761669878092811730953 then 1627 else 1625)) else (if k < 1237944761795978882378104833 then (if k < 1237944761669881941117108240 then 1621 else 1623) else (if k < 1237944761795982730683482121 then 1152 else 1619))) else (if k < 9903822545755960323715891272 then (if k < 9903525036667539536067428368 then (if k < 9903525036667539536067428361 then 1167 else 69207631) else (if k < 9903558093232919623583924233 then 69207643 else 134219353)) else (if k < 79228464745737255718066847760 then (if k < 9903822546890867429813256201 then 134268501 else 188745299) else (if k < 40564838550125678058396201254913 then 134219351 else 146)))))

def routeCode (k : ℕ) : ℕ :=
  (if k < 18014467247833609 then (if k < 549756076098 then (if k < 1075839553 then (if k < 2359881 then (if k < 262225 then routeCodePart0 k else (if k < 786576 then routeCodePart1 k else routeCodePart2 k)) else (if k < 18874883 then (if k < 16777228 then routeCodePart3 k else routeCodePart4 k) else (if k < 134742089 then routeCodePart5 k else routeCodePart6 k))) else (if k < 68736254033 then (if k < 68720001035 then routeCodePart7 k else (if k < 68721836049 then routeCodePart8 k else routeCodePart9 k)) else (if k < 68872572930 then (if k < 68740448259 then routeCodePart10 k else routeCodePart11 k) else (if k < 137443148353 then routeCodePart12 k else routeCodePart13 k)))) else (if k < 4398050705923 then (if k < 549892128898 then (if k < 549757911108 then routeCodePart14 k else (if k < 549772853321 then routeCodePart15 k else routeCodePart16 k)) else (if k < 1099512156736 then (if k < 618477650560 then routeCodePart17 k else routeCodePart18 k) else (if k < 4398047040008 then routeCodePart19 k else routeCodePart20 k))) else (if k < 35184407740426 then (if k < 4947802849282 then (if k < 4399120515592 then routeCodePart21 k else routeCodePart22 k) else (if k < 35184372617288 then routeCodePart23 k else routeCodePart24 k)) else (if k < 282024733049416 then (if k < 35735201906761 then routeCodePart25 k else routeCodePart26 k) else (if k < 18014467231056008 then routeCodePart27 k else routeCodePart28 k))))) else (if k < 144396663186784321 then (if k < 18050132656259074 then (if k < 18014949339038273 then (if k < 18014948265558020 then routeCodePart29 k else (if k < 18014948267655744 then routeCodePart30 k else routeCodePart31 k)) else (if k < 18018796574867466 then (if k < 18018796556255243 then routeCodePart32 k else routeCodePart33 k) else (if k < 18023194603028496 then routeCodePart34 k else routeCodePart35 k))) else (if k < 144115325649289281 then (if k < 144115256795856962 then routeCodePart36 k else (if k < 144115256814206979 then routeCodePart37 k else routeCodePart38 k)) else (if k < 144119586124726275 then (if k < 144115737982664706 then routeCodePart39 k else routeCodePart40 k) else (if k < 144120136029175810 then routeCodePart41 k else routeCodePart42 k)))) else (if k < 9223380832950157321 then (if k < 1152922123084496905 then (if k < 1152921573330518593 then routeCodePart43 k else (if k < 1152922054362923529 then routeCodePart44 k else routeCodePart45 k)) else (if k < 9223372105578446913 then (if k < 1152956688979460113 then routeCodePart46 k else routeCodePart47 k) else (if k < 9223372586644144138 then routeCodePart48 k else routeCodePart49 k))) else (if k < 37778949877905427529856 then (if k < 4722510598126457585680 then (if k < 4722384497336878366729 then routeCodePart50 k else routeCodePart51 k) else (if k < 4723519404924008398920 then routeCodePart52 k else routeCodePart53 k)) else (if k < 302231599018914106048521 then (if k < 37780084785011524894722 then routeCodePart54 k else routeCodePart55 k) else (if k < 19342813131852863485771792 then routeCodePart56 k else routeCodePart57 k))))))

private def perm0 : Equiv.Perm (Fin 6) where
  toFun := ![0,1,2,3,4,5]
  invFun := ![0,1,2,3,4,5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm1 : Equiv.Perm (Fin 6) where
  toFun := ![0,1,2,3,5,4]
  invFun := ![0,1,2,3,5,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm2 : Equiv.Perm (Fin 6) where
  toFun := ![0,1,2,4,3,5]
  invFun := ![0,1,2,4,3,5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm3 : Equiv.Perm (Fin 6) where
  toFun := ![0,1,2,4,5,3]
  invFun := ![0,1,2,5,3,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm4 : Equiv.Perm (Fin 6) where
  toFun := ![0,1,2,5,3,4]
  invFun := ![0,1,2,4,5,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm5 : Equiv.Perm (Fin 6) where
  toFun := ![0,1,2,5,4,3]
  invFun := ![0,1,2,5,4,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm6 : Equiv.Perm (Fin 6) where
  toFun := ![0,1,3,2,4,5]
  invFun := ![0,1,3,2,4,5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm7 : Equiv.Perm (Fin 6) where
  toFun := ![0,1,3,2,5,4]
  invFun := ![0,1,3,2,5,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm8 : Equiv.Perm (Fin 6) where
  toFun := ![0,1,3,4,2,5]
  invFun := ![0,1,4,2,3,5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm9 : Equiv.Perm (Fin 6) where
  toFun := ![0,1,3,4,5,2]
  invFun := ![0,1,5,2,3,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm10 : Equiv.Perm (Fin 6) where
  toFun := ![0,1,3,5,2,4]
  invFun := ![0,1,4,2,5,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm11 : Equiv.Perm (Fin 6) where
  toFun := ![0,1,3,5,4,2]
  invFun := ![0,1,5,2,4,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm12 : Equiv.Perm (Fin 6) where
  toFun := ![0,1,4,2,3,5]
  invFun := ![0,1,3,4,2,5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm13 : Equiv.Perm (Fin 6) where
  toFun := ![0,1,4,2,5,3]
  invFun := ![0,1,3,5,2,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm14 : Equiv.Perm (Fin 6) where
  toFun := ![0,1,4,3,2,5]
  invFun := ![0,1,4,3,2,5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm15 : Equiv.Perm (Fin 6) where
  toFun := ![0,1,4,3,5,2]
  invFun := ![0,1,5,3,2,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm16 : Equiv.Perm (Fin 6) where
  toFun := ![0,1,4,5,2,3]
  invFun := ![0,1,4,5,2,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm17 : Equiv.Perm (Fin 6) where
  toFun := ![0,1,4,5,3,2]
  invFun := ![0,1,5,4,2,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm18 : Equiv.Perm (Fin 6) where
  toFun := ![0,1,5,2,3,4]
  invFun := ![0,1,3,4,5,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm19 : Equiv.Perm (Fin 6) where
  toFun := ![0,1,5,2,4,3]
  invFun := ![0,1,3,5,4,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm20 : Equiv.Perm (Fin 6) where
  toFun := ![0,1,5,3,2,4]
  invFun := ![0,1,4,3,5,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm21 : Equiv.Perm (Fin 6) where
  toFun := ![0,1,5,3,4,2]
  invFun := ![0,1,5,3,4,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm22 : Equiv.Perm (Fin 6) where
  toFun := ![0,1,5,4,2,3]
  invFun := ![0,1,4,5,3,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm23 : Equiv.Perm (Fin 6) where
  toFun := ![0,1,5,4,3,2]
  invFun := ![0,1,5,4,3,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm24 : Equiv.Perm (Fin 6) where
  toFun := ![0,2,1,3,4,5]
  invFun := ![0,2,1,3,4,5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm25 : Equiv.Perm (Fin 6) where
  toFun := ![0,2,1,3,5,4]
  invFun := ![0,2,1,3,5,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm26 : Equiv.Perm (Fin 6) where
  toFun := ![0,2,1,4,3,5]
  invFun := ![0,2,1,4,3,5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm27 : Equiv.Perm (Fin 6) where
  toFun := ![0,2,1,4,5,3]
  invFun := ![0,2,1,5,3,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm28 : Equiv.Perm (Fin 6) where
  toFun := ![0,2,1,5,3,4]
  invFun := ![0,2,1,4,5,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm29 : Equiv.Perm (Fin 6) where
  toFun := ![0,2,1,5,4,3]
  invFun := ![0,2,1,5,4,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm30 : Equiv.Perm (Fin 6) where
  toFun := ![0,2,3,1,4,5]
  invFun := ![0,3,1,2,4,5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm31 : Equiv.Perm (Fin 6) where
  toFun := ![0,2,3,1,5,4]
  invFun := ![0,3,1,2,5,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm32 : Equiv.Perm (Fin 6) where
  toFun := ![0,2,3,4,1,5]
  invFun := ![0,4,1,2,3,5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm33 : Equiv.Perm (Fin 6) where
  toFun := ![0,2,3,4,5,1]
  invFun := ![0,5,1,2,3,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm34 : Equiv.Perm (Fin 6) where
  toFun := ![0,2,3,5,1,4]
  invFun := ![0,4,1,2,5,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm35 : Equiv.Perm (Fin 6) where
  toFun := ![0,2,3,5,4,1]
  invFun := ![0,5,1,2,4,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm36 : Equiv.Perm (Fin 6) where
  toFun := ![0,2,4,1,3,5]
  invFun := ![0,3,1,4,2,5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm37 : Equiv.Perm (Fin 6) where
  toFun := ![0,2,4,1,5,3]
  invFun := ![0,3,1,5,2,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm38 : Equiv.Perm (Fin 6) where
  toFun := ![0,2,4,3,1,5]
  invFun := ![0,4,1,3,2,5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm39 : Equiv.Perm (Fin 6) where
  toFun := ![0,2,4,3,5,1]
  invFun := ![0,5,1,3,2,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm40 : Equiv.Perm (Fin 6) where
  toFun := ![0,2,4,5,1,3]
  invFun := ![0,4,1,5,2,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm41 : Equiv.Perm (Fin 6) where
  toFun := ![0,2,4,5,3,1]
  invFun := ![0,5,1,4,2,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm42 : Equiv.Perm (Fin 6) where
  toFun := ![0,2,5,1,3,4]
  invFun := ![0,3,1,4,5,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm43 : Equiv.Perm (Fin 6) where
  toFun := ![0,2,5,1,4,3]
  invFun := ![0,3,1,5,4,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm44 : Equiv.Perm (Fin 6) where
  toFun := ![0,2,5,3,1,4]
  invFun := ![0,4,1,3,5,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm45 : Equiv.Perm (Fin 6) where
  toFun := ![0,2,5,3,4,1]
  invFun := ![0,5,1,3,4,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm46 : Equiv.Perm (Fin 6) where
  toFun := ![0,2,5,4,1,3]
  invFun := ![0,4,1,5,3,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm47 : Equiv.Perm (Fin 6) where
  toFun := ![0,2,5,4,3,1]
  invFun := ![0,5,1,4,3,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm48 : Equiv.Perm (Fin 6) where
  toFun := ![0,3,1,2,4,5]
  invFun := ![0,2,3,1,4,5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm49 : Equiv.Perm (Fin 6) where
  toFun := ![0,3,1,2,5,4]
  invFun := ![0,2,3,1,5,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm50 : Equiv.Perm (Fin 6) where
  toFun := ![0,3,1,4,2,5]
  invFun := ![0,2,4,1,3,5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm51 : Equiv.Perm (Fin 6) where
  toFun := ![0,3,1,4,5,2]
  invFun := ![0,2,5,1,3,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm52 : Equiv.Perm (Fin 6) where
  toFun := ![0,3,1,5,2,4]
  invFun := ![0,2,4,1,5,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm53 : Equiv.Perm (Fin 6) where
  toFun := ![0,3,1,5,4,2]
  invFun := ![0,2,5,1,4,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm54 : Equiv.Perm (Fin 6) where
  toFun := ![0,3,2,1,4,5]
  invFun := ![0,3,2,1,4,5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm55 : Equiv.Perm (Fin 6) where
  toFun := ![0,3,2,1,5,4]
  invFun := ![0,3,2,1,5,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm56 : Equiv.Perm (Fin 6) where
  toFun := ![0,3,2,4,1,5]
  invFun := ![0,4,2,1,3,5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm57 : Equiv.Perm (Fin 6) where
  toFun := ![0,3,2,4,5,1]
  invFun := ![0,5,2,1,3,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm58 : Equiv.Perm (Fin 6) where
  toFun := ![0,3,2,5,1,4]
  invFun := ![0,4,2,1,5,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm59 : Equiv.Perm (Fin 6) where
  toFun := ![0,3,2,5,4,1]
  invFun := ![0,5,2,1,4,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm60 : Equiv.Perm (Fin 6) where
  toFun := ![0,3,4,1,2,5]
  invFun := ![0,3,4,1,2,5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm61 : Equiv.Perm (Fin 6) where
  toFun := ![0,3,4,1,5,2]
  invFun := ![0,3,5,1,2,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm62 : Equiv.Perm (Fin 6) where
  toFun := ![0,3,4,2,1,5]
  invFun := ![0,4,3,1,2,5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm63 : Equiv.Perm (Fin 6) where
  toFun := ![0,3,4,2,5,1]
  invFun := ![0,5,3,1,2,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm64 : Equiv.Perm (Fin 6) where
  toFun := ![0,3,4,5,1,2]
  invFun := ![0,4,5,1,2,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm65 : Equiv.Perm (Fin 6) where
  toFun := ![0,3,4,5,2,1]
  invFun := ![0,5,4,1,2,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm66 : Equiv.Perm (Fin 6) where
  toFun := ![0,3,5,1,2,4]
  invFun := ![0,3,4,1,5,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm67 : Equiv.Perm (Fin 6) where
  toFun := ![0,3,5,1,4,2]
  invFun := ![0,3,5,1,4,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm68 : Equiv.Perm (Fin 6) where
  toFun := ![0,3,5,2,1,4]
  invFun := ![0,4,3,1,5,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm69 : Equiv.Perm (Fin 6) where
  toFun := ![0,3,5,2,4,1]
  invFun := ![0,5,3,1,4,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm70 : Equiv.Perm (Fin 6) where
  toFun := ![0,3,5,4,1,2]
  invFun := ![0,4,5,1,3,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm71 : Equiv.Perm (Fin 6) where
  toFun := ![0,3,5,4,2,1]
  invFun := ![0,5,4,1,3,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm72 : Equiv.Perm (Fin 6) where
  toFun := ![0,4,1,2,3,5]
  invFun := ![0,2,3,4,1,5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm73 : Equiv.Perm (Fin 6) where
  toFun := ![0,4,1,2,5,3]
  invFun := ![0,2,3,5,1,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm74 : Equiv.Perm (Fin 6) where
  toFun := ![0,4,1,3,2,5]
  invFun := ![0,2,4,3,1,5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm75 : Equiv.Perm (Fin 6) where
  toFun := ![0,4,1,3,5,2]
  invFun := ![0,2,5,3,1,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm76 : Equiv.Perm (Fin 6) where
  toFun := ![0,4,1,5,2,3]
  invFun := ![0,2,4,5,1,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm77 : Equiv.Perm (Fin 6) where
  toFun := ![0,4,1,5,3,2]
  invFun := ![0,2,5,4,1,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm78 : Equiv.Perm (Fin 6) where
  toFun := ![0,4,2,1,3,5]
  invFun := ![0,3,2,4,1,5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm79 : Equiv.Perm (Fin 6) where
  toFun := ![0,4,2,1,5,3]
  invFun := ![0,3,2,5,1,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm80 : Equiv.Perm (Fin 6) where
  toFun := ![0,4,2,3,1,5]
  invFun := ![0,4,2,3,1,5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm81 : Equiv.Perm (Fin 6) where
  toFun := ![0,4,2,3,5,1]
  invFun := ![0,5,2,3,1,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm82 : Equiv.Perm (Fin 6) where
  toFun := ![0,4,2,5,1,3]
  invFun := ![0,4,2,5,1,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm83 : Equiv.Perm (Fin 6) where
  toFun := ![0,4,2,5,3,1]
  invFun := ![0,5,2,4,1,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm84 : Equiv.Perm (Fin 6) where
  toFun := ![0,4,3,1,2,5]
  invFun := ![0,3,4,2,1,5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm85 : Equiv.Perm (Fin 6) where
  toFun := ![0,4,3,1,5,2]
  invFun := ![0,3,5,2,1,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm86 : Equiv.Perm (Fin 6) where
  toFun := ![0,4,3,2,1,5]
  invFun := ![0,4,3,2,1,5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm87 : Equiv.Perm (Fin 6) where
  toFun := ![0,4,3,2,5,1]
  invFun := ![0,5,3,2,1,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm88 : Equiv.Perm (Fin 6) where
  toFun := ![0,4,3,5,1,2]
  invFun := ![0,4,5,2,1,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm89 : Equiv.Perm (Fin 6) where
  toFun := ![0,4,3,5,2,1]
  invFun := ![0,5,4,2,1,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm90 : Equiv.Perm (Fin 6) where
  toFun := ![0,4,5,1,2,3]
  invFun := ![0,3,4,5,1,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm91 : Equiv.Perm (Fin 6) where
  toFun := ![0,4,5,1,3,2]
  invFun := ![0,3,5,4,1,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm92 : Equiv.Perm (Fin 6) where
  toFun := ![0,4,5,2,1,3]
  invFun := ![0,4,3,5,1,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm93 : Equiv.Perm (Fin 6) where
  toFun := ![0,4,5,2,3,1]
  invFun := ![0,5,3,4,1,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm94 : Equiv.Perm (Fin 6) where
  toFun := ![0,4,5,3,1,2]
  invFun := ![0,4,5,3,1,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm95 : Equiv.Perm (Fin 6) where
  toFun := ![0,4,5,3,2,1]
  invFun := ![0,5,4,3,1,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm96 : Equiv.Perm (Fin 6) where
  toFun := ![0,5,1,2,3,4]
  invFun := ![0,2,3,4,5,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm97 : Equiv.Perm (Fin 6) where
  toFun := ![0,5,1,2,4,3]
  invFun := ![0,2,3,5,4,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm98 : Equiv.Perm (Fin 6) where
  toFun := ![0,5,1,3,2,4]
  invFun := ![0,2,4,3,5,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm99 : Equiv.Perm (Fin 6) where
  toFun := ![0,5,1,3,4,2]
  invFun := ![0,2,5,3,4,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm100 : Equiv.Perm (Fin 6) where
  toFun := ![0,5,1,4,2,3]
  invFun := ![0,2,4,5,3,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm101 : Equiv.Perm (Fin 6) where
  toFun := ![0,5,1,4,3,2]
  invFun := ![0,2,5,4,3,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm102 : Equiv.Perm (Fin 6) where
  toFun := ![0,5,2,1,3,4]
  invFun := ![0,3,2,4,5,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm103 : Equiv.Perm (Fin 6) where
  toFun := ![0,5,2,1,4,3]
  invFun := ![0,3,2,5,4,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm104 : Equiv.Perm (Fin 6) where
  toFun := ![0,5,2,3,1,4]
  invFun := ![0,4,2,3,5,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm105 : Equiv.Perm (Fin 6) where
  toFun := ![0,5,2,3,4,1]
  invFun := ![0,5,2,3,4,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm106 : Equiv.Perm (Fin 6) where
  toFun := ![0,5,2,4,1,3]
  invFun := ![0,4,2,5,3,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm107 : Equiv.Perm (Fin 6) where
  toFun := ![0,5,2,4,3,1]
  invFun := ![0,5,2,4,3,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm108 : Equiv.Perm (Fin 6) where
  toFun := ![0,5,3,1,2,4]
  invFun := ![0,3,4,2,5,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm109 : Equiv.Perm (Fin 6) where
  toFun := ![0,5,3,1,4,2]
  invFun := ![0,3,5,2,4,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm110 : Equiv.Perm (Fin 6) where
  toFun := ![0,5,3,2,1,4]
  invFun := ![0,4,3,2,5,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm111 : Equiv.Perm (Fin 6) where
  toFun := ![0,5,3,2,4,1]
  invFun := ![0,5,3,2,4,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm112 : Equiv.Perm (Fin 6) where
  toFun := ![0,5,3,4,1,2]
  invFun := ![0,4,5,2,3,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm113 : Equiv.Perm (Fin 6) where
  toFun := ![0,5,3,4,2,1]
  invFun := ![0,5,4,2,3,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm114 : Equiv.Perm (Fin 6) where
  toFun := ![0,5,4,1,2,3]
  invFun := ![0,3,4,5,2,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm115 : Equiv.Perm (Fin 6) where
  toFun := ![0,5,4,1,3,2]
  invFun := ![0,3,5,4,2,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm116 : Equiv.Perm (Fin 6) where
  toFun := ![0,5,4,2,1,3]
  invFun := ![0,4,3,5,2,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm117 : Equiv.Perm (Fin 6) where
  toFun := ![0,5,4,2,3,1]
  invFun := ![0,5,3,4,2,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm118 : Equiv.Perm (Fin 6) where
  toFun := ![0,5,4,3,1,2]
  invFun := ![0,4,5,3,2,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm119 : Equiv.Perm (Fin 6) where
  toFun := ![0,5,4,3,2,1]
  invFun := ![0,5,4,3,2,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm120 : Equiv.Perm (Fin 6) where
  toFun := ![1,0,2,3,4,5]
  invFun := ![1,0,2,3,4,5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm121 : Equiv.Perm (Fin 6) where
  toFun := ![1,0,2,3,5,4]
  invFun := ![1,0,2,3,5,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm122 : Equiv.Perm (Fin 6) where
  toFun := ![1,0,2,4,3,5]
  invFun := ![1,0,2,4,3,5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm123 : Equiv.Perm (Fin 6) where
  toFun := ![1,0,2,4,5,3]
  invFun := ![1,0,2,5,3,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm124 : Equiv.Perm (Fin 6) where
  toFun := ![1,0,2,5,3,4]
  invFun := ![1,0,2,4,5,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm125 : Equiv.Perm (Fin 6) where
  toFun := ![1,0,2,5,4,3]
  invFun := ![1,0,2,5,4,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm126 : Equiv.Perm (Fin 6) where
  toFun := ![1,0,3,2,4,5]
  invFun := ![1,0,3,2,4,5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm127 : Equiv.Perm (Fin 6) where
  toFun := ![1,0,3,2,5,4]
  invFun := ![1,0,3,2,5,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm128 : Equiv.Perm (Fin 6) where
  toFun := ![1,0,3,4,2,5]
  invFun := ![1,0,4,2,3,5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm129 : Equiv.Perm (Fin 6) where
  toFun := ![1,0,3,4,5,2]
  invFun := ![1,0,5,2,3,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm130 : Equiv.Perm (Fin 6) where
  toFun := ![1,0,3,5,2,4]
  invFun := ![1,0,4,2,5,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm131 : Equiv.Perm (Fin 6) where
  toFun := ![1,0,3,5,4,2]
  invFun := ![1,0,5,2,4,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm132 : Equiv.Perm (Fin 6) where
  toFun := ![1,0,4,2,3,5]
  invFun := ![1,0,3,4,2,5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm133 : Equiv.Perm (Fin 6) where
  toFun := ![1,0,4,2,5,3]
  invFun := ![1,0,3,5,2,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm134 : Equiv.Perm (Fin 6) where
  toFun := ![1,0,4,3,2,5]
  invFun := ![1,0,4,3,2,5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm135 : Equiv.Perm (Fin 6) where
  toFun := ![1,0,4,3,5,2]
  invFun := ![1,0,5,3,2,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm136 : Equiv.Perm (Fin 6) where
  toFun := ![1,0,4,5,2,3]
  invFun := ![1,0,4,5,2,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm137 : Equiv.Perm (Fin 6) where
  toFun := ![1,0,4,5,3,2]
  invFun := ![1,0,5,4,2,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm138 : Equiv.Perm (Fin 6) where
  toFun := ![1,0,5,2,3,4]
  invFun := ![1,0,3,4,5,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm139 : Equiv.Perm (Fin 6) where
  toFun := ![1,0,5,2,4,3]
  invFun := ![1,0,3,5,4,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm140 : Equiv.Perm (Fin 6) where
  toFun := ![1,0,5,3,2,4]
  invFun := ![1,0,4,3,5,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm141 : Equiv.Perm (Fin 6) where
  toFun := ![1,0,5,3,4,2]
  invFun := ![1,0,5,3,4,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm142 : Equiv.Perm (Fin 6) where
  toFun := ![1,0,5,4,2,3]
  invFun := ![1,0,4,5,3,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm143 : Equiv.Perm (Fin 6) where
  toFun := ![1,0,5,4,3,2]
  invFun := ![1,0,5,4,3,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm144 : Equiv.Perm (Fin 6) where
  toFun := ![1,2,0,3,4,5]
  invFun := ![2,0,1,3,4,5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm145 : Equiv.Perm (Fin 6) where
  toFun := ![1,2,0,3,5,4]
  invFun := ![2,0,1,3,5,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm146 : Equiv.Perm (Fin 6) where
  toFun := ![1,2,0,4,3,5]
  invFun := ![2,0,1,4,3,5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm147 : Equiv.Perm (Fin 6) where
  toFun := ![1,2,0,4,5,3]
  invFun := ![2,0,1,5,3,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm148 : Equiv.Perm (Fin 6) where
  toFun := ![1,2,0,5,3,4]
  invFun := ![2,0,1,4,5,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm149 : Equiv.Perm (Fin 6) where
  toFun := ![1,2,0,5,4,3]
  invFun := ![2,0,1,5,4,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm150 : Equiv.Perm (Fin 6) where
  toFun := ![1,2,3,0,4,5]
  invFun := ![3,0,1,2,4,5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm151 : Equiv.Perm (Fin 6) where
  toFun := ![1,2,3,0,5,4]
  invFun := ![3,0,1,2,5,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm152 : Equiv.Perm (Fin 6) where
  toFun := ![1,2,3,4,0,5]
  invFun := ![4,0,1,2,3,5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm153 : Equiv.Perm (Fin 6) where
  toFun := ![1,2,3,4,5,0]
  invFun := ![5,0,1,2,3,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm154 : Equiv.Perm (Fin 6) where
  toFun := ![1,2,3,5,0,4]
  invFun := ![4,0,1,2,5,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm155 : Equiv.Perm (Fin 6) where
  toFun := ![1,2,3,5,4,0]
  invFun := ![5,0,1,2,4,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm156 : Equiv.Perm (Fin 6) where
  toFun := ![1,2,4,0,3,5]
  invFun := ![3,0,1,4,2,5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm157 : Equiv.Perm (Fin 6) where
  toFun := ![1,2,4,0,5,3]
  invFun := ![3,0,1,5,2,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm158 : Equiv.Perm (Fin 6) where
  toFun := ![1,2,4,3,0,5]
  invFun := ![4,0,1,3,2,5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm159 : Equiv.Perm (Fin 6) where
  toFun := ![1,2,4,3,5,0]
  invFun := ![5,0,1,3,2,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm160 : Equiv.Perm (Fin 6) where
  toFun := ![1,2,4,5,0,3]
  invFun := ![4,0,1,5,2,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm161 : Equiv.Perm (Fin 6) where
  toFun := ![1,2,4,5,3,0]
  invFun := ![5,0,1,4,2,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm162 : Equiv.Perm (Fin 6) where
  toFun := ![1,2,5,0,3,4]
  invFun := ![3,0,1,4,5,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm163 : Equiv.Perm (Fin 6) where
  toFun := ![1,2,5,0,4,3]
  invFun := ![3,0,1,5,4,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm164 : Equiv.Perm (Fin 6) where
  toFun := ![1,2,5,3,0,4]
  invFun := ![4,0,1,3,5,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm165 : Equiv.Perm (Fin 6) where
  toFun := ![1,2,5,3,4,0]
  invFun := ![5,0,1,3,4,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm166 : Equiv.Perm (Fin 6) where
  toFun := ![1,2,5,4,0,3]
  invFun := ![4,0,1,5,3,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm167 : Equiv.Perm (Fin 6) where
  toFun := ![1,2,5,4,3,0]
  invFun := ![5,0,1,4,3,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm168 : Equiv.Perm (Fin 6) where
  toFun := ![1,3,0,2,4,5]
  invFun := ![2,0,3,1,4,5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm169 : Equiv.Perm (Fin 6) where
  toFun := ![1,3,0,2,5,4]
  invFun := ![2,0,3,1,5,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm170 : Equiv.Perm (Fin 6) where
  toFun := ![1,3,0,4,2,5]
  invFun := ![2,0,4,1,3,5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm171 : Equiv.Perm (Fin 6) where
  toFun := ![1,3,0,4,5,2]
  invFun := ![2,0,5,1,3,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm172 : Equiv.Perm (Fin 6) where
  toFun := ![1,3,0,5,2,4]
  invFun := ![2,0,4,1,5,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm173 : Equiv.Perm (Fin 6) where
  toFun := ![1,3,0,5,4,2]
  invFun := ![2,0,5,1,4,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm174 : Equiv.Perm (Fin 6) where
  toFun := ![1,3,2,0,4,5]
  invFun := ![3,0,2,1,4,5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm175 : Equiv.Perm (Fin 6) where
  toFun := ![1,3,2,0,5,4]
  invFun := ![3,0,2,1,5,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm176 : Equiv.Perm (Fin 6) where
  toFun := ![1,3,2,4,0,5]
  invFun := ![4,0,2,1,3,5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm177 : Equiv.Perm (Fin 6) where
  toFun := ![1,3,2,4,5,0]
  invFun := ![5,0,2,1,3,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm178 : Equiv.Perm (Fin 6) where
  toFun := ![1,3,2,5,0,4]
  invFun := ![4,0,2,1,5,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm179 : Equiv.Perm (Fin 6) where
  toFun := ![1,3,2,5,4,0]
  invFun := ![5,0,2,1,4,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm180 : Equiv.Perm (Fin 6) where
  toFun := ![1,3,4,0,2,5]
  invFun := ![3,0,4,1,2,5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm181 : Equiv.Perm (Fin 6) where
  toFun := ![1,3,4,0,5,2]
  invFun := ![3,0,5,1,2,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm182 : Equiv.Perm (Fin 6) where
  toFun := ![1,3,4,2,0,5]
  invFun := ![4,0,3,1,2,5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm183 : Equiv.Perm (Fin 6) where
  toFun := ![1,3,4,2,5,0]
  invFun := ![5,0,3,1,2,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm184 : Equiv.Perm (Fin 6) where
  toFun := ![1,3,4,5,0,2]
  invFun := ![4,0,5,1,2,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm185 : Equiv.Perm (Fin 6) where
  toFun := ![1,3,4,5,2,0]
  invFun := ![5,0,4,1,2,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm186 : Equiv.Perm (Fin 6) where
  toFun := ![1,3,5,0,2,4]
  invFun := ![3,0,4,1,5,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm187 : Equiv.Perm (Fin 6) where
  toFun := ![1,3,5,0,4,2]
  invFun := ![3,0,5,1,4,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm188 : Equiv.Perm (Fin 6) where
  toFun := ![1,3,5,2,0,4]
  invFun := ![4,0,3,1,5,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm189 : Equiv.Perm (Fin 6) where
  toFun := ![1,3,5,2,4,0]
  invFun := ![5,0,3,1,4,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm190 : Equiv.Perm (Fin 6) where
  toFun := ![1,3,5,4,0,2]
  invFun := ![4,0,5,1,3,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm191 : Equiv.Perm (Fin 6) where
  toFun := ![1,3,5,4,2,0]
  invFun := ![5,0,4,1,3,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm192 : Equiv.Perm (Fin 6) where
  toFun := ![1,4,0,2,3,5]
  invFun := ![2,0,3,4,1,5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm193 : Equiv.Perm (Fin 6) where
  toFun := ![1,4,0,2,5,3]
  invFun := ![2,0,3,5,1,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm194 : Equiv.Perm (Fin 6) where
  toFun := ![1,4,0,3,2,5]
  invFun := ![2,0,4,3,1,5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm195 : Equiv.Perm (Fin 6) where
  toFun := ![1,4,0,3,5,2]
  invFun := ![2,0,5,3,1,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm196 : Equiv.Perm (Fin 6) where
  toFun := ![1,4,0,5,2,3]
  invFun := ![2,0,4,5,1,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm197 : Equiv.Perm (Fin 6) where
  toFun := ![1,4,0,5,3,2]
  invFun := ![2,0,5,4,1,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm198 : Equiv.Perm (Fin 6) where
  toFun := ![1,4,2,0,3,5]
  invFun := ![3,0,2,4,1,5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm199 : Equiv.Perm (Fin 6) where
  toFun := ![1,4,2,0,5,3]
  invFun := ![3,0,2,5,1,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm200 : Equiv.Perm (Fin 6) where
  toFun := ![1,4,2,3,0,5]
  invFun := ![4,0,2,3,1,5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm201 : Equiv.Perm (Fin 6) where
  toFun := ![1,4,2,3,5,0]
  invFun := ![5,0,2,3,1,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm202 : Equiv.Perm (Fin 6) where
  toFun := ![1,4,2,5,0,3]
  invFun := ![4,0,2,5,1,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm203 : Equiv.Perm (Fin 6) where
  toFun := ![1,4,2,5,3,0]
  invFun := ![5,0,2,4,1,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm204 : Equiv.Perm (Fin 6) where
  toFun := ![1,4,3,0,2,5]
  invFun := ![3,0,4,2,1,5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm205 : Equiv.Perm (Fin 6) where
  toFun := ![1,4,3,0,5,2]
  invFun := ![3,0,5,2,1,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm206 : Equiv.Perm (Fin 6) where
  toFun := ![1,4,3,2,0,5]
  invFun := ![4,0,3,2,1,5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm207 : Equiv.Perm (Fin 6) where
  toFun := ![1,4,3,2,5,0]
  invFun := ![5,0,3,2,1,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm208 : Equiv.Perm (Fin 6) where
  toFun := ![1,4,3,5,0,2]
  invFun := ![4,0,5,2,1,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm209 : Equiv.Perm (Fin 6) where
  toFun := ![1,4,3,5,2,0]
  invFun := ![5,0,4,2,1,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm210 : Equiv.Perm (Fin 6) where
  toFun := ![1,4,5,0,2,3]
  invFun := ![3,0,4,5,1,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm211 : Equiv.Perm (Fin 6) where
  toFun := ![1,4,5,0,3,2]
  invFun := ![3,0,5,4,1,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm212 : Equiv.Perm (Fin 6) where
  toFun := ![1,4,5,2,0,3]
  invFun := ![4,0,3,5,1,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm213 : Equiv.Perm (Fin 6) where
  toFun := ![1,4,5,2,3,0]
  invFun := ![5,0,3,4,1,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm214 : Equiv.Perm (Fin 6) where
  toFun := ![1,4,5,3,0,2]
  invFun := ![4,0,5,3,1,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm215 : Equiv.Perm (Fin 6) where
  toFun := ![1,4,5,3,2,0]
  invFun := ![5,0,4,3,1,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm216 : Equiv.Perm (Fin 6) where
  toFun := ![1,5,0,2,3,4]
  invFun := ![2,0,3,4,5,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm217 : Equiv.Perm (Fin 6) where
  toFun := ![1,5,0,2,4,3]
  invFun := ![2,0,3,5,4,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm218 : Equiv.Perm (Fin 6) where
  toFun := ![1,5,0,3,2,4]
  invFun := ![2,0,4,3,5,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm219 : Equiv.Perm (Fin 6) where
  toFun := ![1,5,0,3,4,2]
  invFun := ![2,0,5,3,4,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm220 : Equiv.Perm (Fin 6) where
  toFun := ![1,5,0,4,2,3]
  invFun := ![2,0,4,5,3,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm221 : Equiv.Perm (Fin 6) where
  toFun := ![1,5,0,4,3,2]
  invFun := ![2,0,5,4,3,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm222 : Equiv.Perm (Fin 6) where
  toFun := ![1,5,2,0,3,4]
  invFun := ![3,0,2,4,5,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm223 : Equiv.Perm (Fin 6) where
  toFun := ![1,5,2,0,4,3]
  invFun := ![3,0,2,5,4,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm224 : Equiv.Perm (Fin 6) where
  toFun := ![1,5,2,3,0,4]
  invFun := ![4,0,2,3,5,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm225 : Equiv.Perm (Fin 6) where
  toFun := ![1,5,2,3,4,0]
  invFun := ![5,0,2,3,4,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm226 : Equiv.Perm (Fin 6) where
  toFun := ![1,5,2,4,0,3]
  invFun := ![4,0,2,5,3,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm227 : Equiv.Perm (Fin 6) where
  toFun := ![1,5,2,4,3,0]
  invFun := ![5,0,2,4,3,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm228 : Equiv.Perm (Fin 6) where
  toFun := ![1,5,3,0,2,4]
  invFun := ![3,0,4,2,5,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm229 : Equiv.Perm (Fin 6) where
  toFun := ![1,5,3,0,4,2]
  invFun := ![3,0,5,2,4,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm230 : Equiv.Perm (Fin 6) where
  toFun := ![1,5,3,2,0,4]
  invFun := ![4,0,3,2,5,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm231 : Equiv.Perm (Fin 6) where
  toFun := ![1,5,3,2,4,0]
  invFun := ![5,0,3,2,4,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm232 : Equiv.Perm (Fin 6) where
  toFun := ![1,5,3,4,0,2]
  invFun := ![4,0,5,2,3,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm233 : Equiv.Perm (Fin 6) where
  toFun := ![1,5,3,4,2,0]
  invFun := ![5,0,4,2,3,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm234 : Equiv.Perm (Fin 6) where
  toFun := ![1,5,4,0,2,3]
  invFun := ![3,0,4,5,2,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm235 : Equiv.Perm (Fin 6) where
  toFun := ![1,5,4,0,3,2]
  invFun := ![3,0,5,4,2,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm236 : Equiv.Perm (Fin 6) where
  toFun := ![1,5,4,2,0,3]
  invFun := ![4,0,3,5,2,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm237 : Equiv.Perm (Fin 6) where
  toFun := ![1,5,4,2,3,0]
  invFun := ![5,0,3,4,2,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm238 : Equiv.Perm (Fin 6) where
  toFun := ![1,5,4,3,0,2]
  invFun := ![4,0,5,3,2,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm239 : Equiv.Perm (Fin 6) where
  toFun := ![1,5,4,3,2,0]
  invFun := ![5,0,4,3,2,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm240 : Equiv.Perm (Fin 6) where
  toFun := ![2,0,1,3,4,5]
  invFun := ![1,2,0,3,4,5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm241 : Equiv.Perm (Fin 6) where
  toFun := ![2,0,1,3,5,4]
  invFun := ![1,2,0,3,5,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm242 : Equiv.Perm (Fin 6) where
  toFun := ![2,0,1,4,3,5]
  invFun := ![1,2,0,4,3,5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm243 : Equiv.Perm (Fin 6) where
  toFun := ![2,0,1,4,5,3]
  invFun := ![1,2,0,5,3,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm244 : Equiv.Perm (Fin 6) where
  toFun := ![2,0,1,5,3,4]
  invFun := ![1,2,0,4,5,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm245 : Equiv.Perm (Fin 6) where
  toFun := ![2,0,1,5,4,3]
  invFun := ![1,2,0,5,4,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm246 : Equiv.Perm (Fin 6) where
  toFun := ![2,0,3,1,4,5]
  invFun := ![1,3,0,2,4,5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm247 : Equiv.Perm (Fin 6) where
  toFun := ![2,0,3,1,5,4]
  invFun := ![1,3,0,2,5,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm248 : Equiv.Perm (Fin 6) where
  toFun := ![2,0,3,4,1,5]
  invFun := ![1,4,0,2,3,5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm249 : Equiv.Perm (Fin 6) where
  toFun := ![2,0,3,4,5,1]
  invFun := ![1,5,0,2,3,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm250 : Equiv.Perm (Fin 6) where
  toFun := ![2,0,3,5,1,4]
  invFun := ![1,4,0,2,5,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm251 : Equiv.Perm (Fin 6) where
  toFun := ![2,0,3,5,4,1]
  invFun := ![1,5,0,2,4,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm252 : Equiv.Perm (Fin 6) where
  toFun := ![2,0,4,1,3,5]
  invFun := ![1,3,0,4,2,5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm253 : Equiv.Perm (Fin 6) where
  toFun := ![2,0,4,1,5,3]
  invFun := ![1,3,0,5,2,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm254 : Equiv.Perm (Fin 6) where
  toFun := ![2,0,4,3,1,5]
  invFun := ![1,4,0,3,2,5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm255 : Equiv.Perm (Fin 6) where
  toFun := ![2,0,4,3,5,1]
  invFun := ![1,5,0,3,2,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm256 : Equiv.Perm (Fin 6) where
  toFun := ![2,0,4,5,1,3]
  invFun := ![1,4,0,5,2,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm257 : Equiv.Perm (Fin 6) where
  toFun := ![2,0,4,5,3,1]
  invFun := ![1,5,0,4,2,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm258 : Equiv.Perm (Fin 6) where
  toFun := ![2,0,5,1,3,4]
  invFun := ![1,3,0,4,5,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm259 : Equiv.Perm (Fin 6) where
  toFun := ![2,0,5,1,4,3]
  invFun := ![1,3,0,5,4,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm260 : Equiv.Perm (Fin 6) where
  toFun := ![2,0,5,3,1,4]
  invFun := ![1,4,0,3,5,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm261 : Equiv.Perm (Fin 6) where
  toFun := ![2,0,5,3,4,1]
  invFun := ![1,5,0,3,4,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm262 : Equiv.Perm (Fin 6) where
  toFun := ![2,0,5,4,1,3]
  invFun := ![1,4,0,5,3,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm263 : Equiv.Perm (Fin 6) where
  toFun := ![2,0,5,4,3,1]
  invFun := ![1,5,0,4,3,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm264 : Equiv.Perm (Fin 6) where
  toFun := ![2,1,0,3,4,5]
  invFun := ![2,1,0,3,4,5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm265 : Equiv.Perm (Fin 6) where
  toFun := ![2,1,0,3,5,4]
  invFun := ![2,1,0,3,5,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm266 : Equiv.Perm (Fin 6) where
  toFun := ![2,1,0,4,3,5]
  invFun := ![2,1,0,4,3,5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm267 : Equiv.Perm (Fin 6) where
  toFun := ![2,1,0,4,5,3]
  invFun := ![2,1,0,5,3,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm268 : Equiv.Perm (Fin 6) where
  toFun := ![2,1,0,5,3,4]
  invFun := ![2,1,0,4,5,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm269 : Equiv.Perm (Fin 6) where
  toFun := ![2,1,0,5,4,3]
  invFun := ![2,1,0,5,4,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm270 : Equiv.Perm (Fin 6) where
  toFun := ![2,1,3,0,4,5]
  invFun := ![3,1,0,2,4,5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm271 : Equiv.Perm (Fin 6) where
  toFun := ![2,1,3,0,5,4]
  invFun := ![3,1,0,2,5,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm272 : Equiv.Perm (Fin 6) where
  toFun := ![2,1,3,4,0,5]
  invFun := ![4,1,0,2,3,5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm273 : Equiv.Perm (Fin 6) where
  toFun := ![2,1,3,4,5,0]
  invFun := ![5,1,0,2,3,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm274 : Equiv.Perm (Fin 6) where
  toFun := ![2,1,3,5,0,4]
  invFun := ![4,1,0,2,5,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm275 : Equiv.Perm (Fin 6) where
  toFun := ![2,1,3,5,4,0]
  invFun := ![5,1,0,2,4,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm276 : Equiv.Perm (Fin 6) where
  toFun := ![2,1,4,0,3,5]
  invFun := ![3,1,0,4,2,5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm277 : Equiv.Perm (Fin 6) where
  toFun := ![2,1,4,0,5,3]
  invFun := ![3,1,0,5,2,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm278 : Equiv.Perm (Fin 6) where
  toFun := ![2,1,4,3,0,5]
  invFun := ![4,1,0,3,2,5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm279 : Equiv.Perm (Fin 6) where
  toFun := ![2,1,4,3,5,0]
  invFun := ![5,1,0,3,2,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm280 : Equiv.Perm (Fin 6) where
  toFun := ![2,1,4,5,0,3]
  invFun := ![4,1,0,5,2,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm281 : Equiv.Perm (Fin 6) where
  toFun := ![2,1,4,5,3,0]
  invFun := ![5,1,0,4,2,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm282 : Equiv.Perm (Fin 6) where
  toFun := ![2,1,5,0,3,4]
  invFun := ![3,1,0,4,5,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm283 : Equiv.Perm (Fin 6) where
  toFun := ![2,1,5,0,4,3]
  invFun := ![3,1,0,5,4,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm284 : Equiv.Perm (Fin 6) where
  toFun := ![2,1,5,3,0,4]
  invFun := ![4,1,0,3,5,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm285 : Equiv.Perm (Fin 6) where
  toFun := ![2,1,5,3,4,0]
  invFun := ![5,1,0,3,4,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm286 : Equiv.Perm (Fin 6) where
  toFun := ![2,1,5,4,0,3]
  invFun := ![4,1,0,5,3,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm287 : Equiv.Perm (Fin 6) where
  toFun := ![2,1,5,4,3,0]
  invFun := ![5,1,0,4,3,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm288 : Equiv.Perm (Fin 6) where
  toFun := ![2,3,0,1,4,5]
  invFun := ![2,3,0,1,4,5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm289 : Equiv.Perm (Fin 6) where
  toFun := ![2,3,0,1,5,4]
  invFun := ![2,3,0,1,5,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm290 : Equiv.Perm (Fin 6) where
  toFun := ![2,3,0,4,1,5]
  invFun := ![2,4,0,1,3,5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm291 : Equiv.Perm (Fin 6) where
  toFun := ![2,3,0,4,5,1]
  invFun := ![2,5,0,1,3,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm292 : Equiv.Perm (Fin 6) where
  toFun := ![2,3,0,5,1,4]
  invFun := ![2,4,0,1,5,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm293 : Equiv.Perm (Fin 6) where
  toFun := ![2,3,0,5,4,1]
  invFun := ![2,5,0,1,4,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm294 : Equiv.Perm (Fin 6) where
  toFun := ![2,3,1,0,4,5]
  invFun := ![3,2,0,1,4,5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm295 : Equiv.Perm (Fin 6) where
  toFun := ![2,3,1,0,5,4]
  invFun := ![3,2,0,1,5,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm296 : Equiv.Perm (Fin 6) where
  toFun := ![2,3,1,4,0,5]
  invFun := ![4,2,0,1,3,5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm297 : Equiv.Perm (Fin 6) where
  toFun := ![2,3,1,4,5,0]
  invFun := ![5,2,0,1,3,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm298 : Equiv.Perm (Fin 6) where
  toFun := ![2,3,1,5,0,4]
  invFun := ![4,2,0,1,5,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm299 : Equiv.Perm (Fin 6) where
  toFun := ![2,3,1,5,4,0]
  invFun := ![5,2,0,1,4,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm300 : Equiv.Perm (Fin 6) where
  toFun := ![2,3,4,0,1,5]
  invFun := ![3,4,0,1,2,5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm301 : Equiv.Perm (Fin 6) where
  toFun := ![2,3,4,0,5,1]
  invFun := ![3,5,0,1,2,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm302 : Equiv.Perm (Fin 6) where
  toFun := ![2,3,4,1,0,5]
  invFun := ![4,3,0,1,2,5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm303 : Equiv.Perm (Fin 6) where
  toFun := ![2,3,4,1,5,0]
  invFun := ![5,3,0,1,2,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm304 : Equiv.Perm (Fin 6) where
  toFun := ![2,3,4,5,0,1]
  invFun := ![4,5,0,1,2,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm305 : Equiv.Perm (Fin 6) where
  toFun := ![2,3,4,5,1,0]
  invFun := ![5,4,0,1,2,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm306 : Equiv.Perm (Fin 6) where
  toFun := ![2,3,5,0,1,4]
  invFun := ![3,4,0,1,5,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm307 : Equiv.Perm (Fin 6) where
  toFun := ![2,3,5,0,4,1]
  invFun := ![3,5,0,1,4,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm308 : Equiv.Perm (Fin 6) where
  toFun := ![2,3,5,1,0,4]
  invFun := ![4,3,0,1,5,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm309 : Equiv.Perm (Fin 6) where
  toFun := ![2,3,5,1,4,0]
  invFun := ![5,3,0,1,4,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm310 : Equiv.Perm (Fin 6) where
  toFun := ![2,3,5,4,0,1]
  invFun := ![4,5,0,1,3,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm311 : Equiv.Perm (Fin 6) where
  toFun := ![2,3,5,4,1,0]
  invFun := ![5,4,0,1,3,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm312 : Equiv.Perm (Fin 6) where
  toFun := ![2,4,0,1,3,5]
  invFun := ![2,3,0,4,1,5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm313 : Equiv.Perm (Fin 6) where
  toFun := ![2,4,0,1,5,3]
  invFun := ![2,3,0,5,1,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm314 : Equiv.Perm (Fin 6) where
  toFun := ![2,4,0,3,1,5]
  invFun := ![2,4,0,3,1,5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm315 : Equiv.Perm (Fin 6) where
  toFun := ![2,4,0,3,5,1]
  invFun := ![2,5,0,3,1,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm316 : Equiv.Perm (Fin 6) where
  toFun := ![2,4,0,5,1,3]
  invFun := ![2,4,0,5,1,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm317 : Equiv.Perm (Fin 6) where
  toFun := ![2,4,0,5,3,1]
  invFun := ![2,5,0,4,1,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm318 : Equiv.Perm (Fin 6) where
  toFun := ![2,4,1,0,3,5]
  invFun := ![3,2,0,4,1,5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm319 : Equiv.Perm (Fin 6) where
  toFun := ![2,4,1,0,5,3]
  invFun := ![3,2,0,5,1,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm320 : Equiv.Perm (Fin 6) where
  toFun := ![2,4,1,3,0,5]
  invFun := ![4,2,0,3,1,5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm321 : Equiv.Perm (Fin 6) where
  toFun := ![2,4,1,3,5,0]
  invFun := ![5,2,0,3,1,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm322 : Equiv.Perm (Fin 6) where
  toFun := ![2,4,1,5,0,3]
  invFun := ![4,2,0,5,1,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm323 : Equiv.Perm (Fin 6) where
  toFun := ![2,4,1,5,3,0]
  invFun := ![5,2,0,4,1,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm324 : Equiv.Perm (Fin 6) where
  toFun := ![2,4,3,0,1,5]
  invFun := ![3,4,0,2,1,5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm325 : Equiv.Perm (Fin 6) where
  toFun := ![2,4,3,0,5,1]
  invFun := ![3,5,0,2,1,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm326 : Equiv.Perm (Fin 6) where
  toFun := ![2,4,3,1,0,5]
  invFun := ![4,3,0,2,1,5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm327 : Equiv.Perm (Fin 6) where
  toFun := ![2,4,3,1,5,0]
  invFun := ![5,3,0,2,1,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm328 : Equiv.Perm (Fin 6) where
  toFun := ![2,4,3,5,0,1]
  invFun := ![4,5,0,2,1,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm329 : Equiv.Perm (Fin 6) where
  toFun := ![2,4,3,5,1,0]
  invFun := ![5,4,0,2,1,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm330 : Equiv.Perm (Fin 6) where
  toFun := ![2,4,5,0,1,3]
  invFun := ![3,4,0,5,1,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm331 : Equiv.Perm (Fin 6) where
  toFun := ![2,4,5,0,3,1]
  invFun := ![3,5,0,4,1,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm332 : Equiv.Perm (Fin 6) where
  toFun := ![2,4,5,1,0,3]
  invFun := ![4,3,0,5,1,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm333 : Equiv.Perm (Fin 6) where
  toFun := ![2,4,5,1,3,0]
  invFun := ![5,3,0,4,1,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm334 : Equiv.Perm (Fin 6) where
  toFun := ![2,4,5,3,0,1]
  invFun := ![4,5,0,3,1,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm335 : Equiv.Perm (Fin 6) where
  toFun := ![2,4,5,3,1,0]
  invFun := ![5,4,0,3,1,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm336 : Equiv.Perm (Fin 6) where
  toFun := ![2,5,0,1,3,4]
  invFun := ![2,3,0,4,5,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm337 : Equiv.Perm (Fin 6) where
  toFun := ![2,5,0,1,4,3]
  invFun := ![2,3,0,5,4,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm338 : Equiv.Perm (Fin 6) where
  toFun := ![2,5,0,3,1,4]
  invFun := ![2,4,0,3,5,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm339 : Equiv.Perm (Fin 6) where
  toFun := ![2,5,0,3,4,1]
  invFun := ![2,5,0,3,4,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm340 : Equiv.Perm (Fin 6) where
  toFun := ![2,5,0,4,1,3]
  invFun := ![2,4,0,5,3,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm341 : Equiv.Perm (Fin 6) where
  toFun := ![2,5,0,4,3,1]
  invFun := ![2,5,0,4,3,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm342 : Equiv.Perm (Fin 6) where
  toFun := ![2,5,1,0,3,4]
  invFun := ![3,2,0,4,5,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm343 : Equiv.Perm (Fin 6) where
  toFun := ![2,5,1,0,4,3]
  invFun := ![3,2,0,5,4,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm344 : Equiv.Perm (Fin 6) where
  toFun := ![2,5,1,3,0,4]
  invFun := ![4,2,0,3,5,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm345 : Equiv.Perm (Fin 6) where
  toFun := ![2,5,1,3,4,0]
  invFun := ![5,2,0,3,4,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm346 : Equiv.Perm (Fin 6) where
  toFun := ![2,5,1,4,0,3]
  invFun := ![4,2,0,5,3,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm347 : Equiv.Perm (Fin 6) where
  toFun := ![2,5,1,4,3,0]
  invFun := ![5,2,0,4,3,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm348 : Equiv.Perm (Fin 6) where
  toFun := ![2,5,3,0,1,4]
  invFun := ![3,4,0,2,5,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm349 : Equiv.Perm (Fin 6) where
  toFun := ![2,5,3,0,4,1]
  invFun := ![3,5,0,2,4,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm350 : Equiv.Perm (Fin 6) where
  toFun := ![2,5,3,1,0,4]
  invFun := ![4,3,0,2,5,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm351 : Equiv.Perm (Fin 6) where
  toFun := ![2,5,3,1,4,0]
  invFun := ![5,3,0,2,4,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm352 : Equiv.Perm (Fin 6) where
  toFun := ![2,5,3,4,0,1]
  invFun := ![4,5,0,2,3,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm353 : Equiv.Perm (Fin 6) where
  toFun := ![2,5,3,4,1,0]
  invFun := ![5,4,0,2,3,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm354 : Equiv.Perm (Fin 6) where
  toFun := ![2,5,4,0,1,3]
  invFun := ![3,4,0,5,2,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm355 : Equiv.Perm (Fin 6) where
  toFun := ![2,5,4,0,3,1]
  invFun := ![3,5,0,4,2,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm356 : Equiv.Perm (Fin 6) where
  toFun := ![2,5,4,1,0,3]
  invFun := ![4,3,0,5,2,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm357 : Equiv.Perm (Fin 6) where
  toFun := ![2,5,4,1,3,0]
  invFun := ![5,3,0,4,2,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm358 : Equiv.Perm (Fin 6) where
  toFun := ![2,5,4,3,0,1]
  invFun := ![4,5,0,3,2,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm359 : Equiv.Perm (Fin 6) where
  toFun := ![2,5,4,3,1,0]
  invFun := ![5,4,0,3,2,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm360 : Equiv.Perm (Fin 6) where
  toFun := ![3,0,1,2,4,5]
  invFun := ![1,2,3,0,4,5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm361 : Equiv.Perm (Fin 6) where
  toFun := ![3,0,1,2,5,4]
  invFun := ![1,2,3,0,5,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm362 : Equiv.Perm (Fin 6) where
  toFun := ![3,0,1,4,2,5]
  invFun := ![1,2,4,0,3,5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm363 : Equiv.Perm (Fin 6) where
  toFun := ![3,0,1,4,5,2]
  invFun := ![1,2,5,0,3,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm364 : Equiv.Perm (Fin 6) where
  toFun := ![3,0,1,5,2,4]
  invFun := ![1,2,4,0,5,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm365 : Equiv.Perm (Fin 6) where
  toFun := ![3,0,1,5,4,2]
  invFun := ![1,2,5,0,4,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm366 : Equiv.Perm (Fin 6) where
  toFun := ![3,0,2,1,4,5]
  invFun := ![1,3,2,0,4,5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm367 : Equiv.Perm (Fin 6) where
  toFun := ![3,0,2,1,5,4]
  invFun := ![1,3,2,0,5,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm368 : Equiv.Perm (Fin 6) where
  toFun := ![3,0,2,4,1,5]
  invFun := ![1,4,2,0,3,5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm369 : Equiv.Perm (Fin 6) where
  toFun := ![3,0,2,4,5,1]
  invFun := ![1,5,2,0,3,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm370 : Equiv.Perm (Fin 6) where
  toFun := ![3,0,2,5,1,4]
  invFun := ![1,4,2,0,5,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm371 : Equiv.Perm (Fin 6) where
  toFun := ![3,0,2,5,4,1]
  invFun := ![1,5,2,0,4,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm372 : Equiv.Perm (Fin 6) where
  toFun := ![3,0,4,1,2,5]
  invFun := ![1,3,4,0,2,5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm373 : Equiv.Perm (Fin 6) where
  toFun := ![3,0,4,1,5,2]
  invFun := ![1,3,5,0,2,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm374 : Equiv.Perm (Fin 6) where
  toFun := ![3,0,4,2,1,5]
  invFun := ![1,4,3,0,2,5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm375 : Equiv.Perm (Fin 6) where
  toFun := ![3,0,4,2,5,1]
  invFun := ![1,5,3,0,2,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm376 : Equiv.Perm (Fin 6) where
  toFun := ![3,0,4,5,1,2]
  invFun := ![1,4,5,0,2,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm377 : Equiv.Perm (Fin 6) where
  toFun := ![3,0,4,5,2,1]
  invFun := ![1,5,4,0,2,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm378 : Equiv.Perm (Fin 6) where
  toFun := ![3,0,5,1,2,4]
  invFun := ![1,3,4,0,5,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm379 : Equiv.Perm (Fin 6) where
  toFun := ![3,0,5,1,4,2]
  invFun := ![1,3,5,0,4,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm380 : Equiv.Perm (Fin 6) where
  toFun := ![3,0,5,2,1,4]
  invFun := ![1,4,3,0,5,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm381 : Equiv.Perm (Fin 6) where
  toFun := ![3,0,5,2,4,1]
  invFun := ![1,5,3,0,4,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm382 : Equiv.Perm (Fin 6) where
  toFun := ![3,0,5,4,1,2]
  invFun := ![1,4,5,0,3,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm383 : Equiv.Perm (Fin 6) where
  toFun := ![3,0,5,4,2,1]
  invFun := ![1,5,4,0,3,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm384 : Equiv.Perm (Fin 6) where
  toFun := ![3,1,0,2,4,5]
  invFun := ![2,1,3,0,4,5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm385 : Equiv.Perm (Fin 6) where
  toFun := ![3,1,0,2,5,4]
  invFun := ![2,1,3,0,5,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm386 : Equiv.Perm (Fin 6) where
  toFun := ![3,1,0,4,2,5]
  invFun := ![2,1,4,0,3,5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm387 : Equiv.Perm (Fin 6) where
  toFun := ![3,1,0,4,5,2]
  invFun := ![2,1,5,0,3,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm388 : Equiv.Perm (Fin 6) where
  toFun := ![3,1,0,5,2,4]
  invFun := ![2,1,4,0,5,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm389 : Equiv.Perm (Fin 6) where
  toFun := ![3,1,0,5,4,2]
  invFun := ![2,1,5,0,4,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm390 : Equiv.Perm (Fin 6) where
  toFun := ![3,1,2,0,4,5]
  invFun := ![3,1,2,0,4,5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm391 : Equiv.Perm (Fin 6) where
  toFun := ![3,1,2,0,5,4]
  invFun := ![3,1,2,0,5,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm392 : Equiv.Perm (Fin 6) where
  toFun := ![3,1,2,4,0,5]
  invFun := ![4,1,2,0,3,5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm393 : Equiv.Perm (Fin 6) where
  toFun := ![3,1,2,4,5,0]
  invFun := ![5,1,2,0,3,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm394 : Equiv.Perm (Fin 6) where
  toFun := ![3,1,2,5,0,4]
  invFun := ![4,1,2,0,5,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm395 : Equiv.Perm (Fin 6) where
  toFun := ![3,1,2,5,4,0]
  invFun := ![5,1,2,0,4,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm396 : Equiv.Perm (Fin 6) where
  toFun := ![3,1,4,0,2,5]
  invFun := ![3,1,4,0,2,5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm397 : Equiv.Perm (Fin 6) where
  toFun := ![3,1,4,0,5,2]
  invFun := ![3,1,5,0,2,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm398 : Equiv.Perm (Fin 6) where
  toFun := ![3,1,4,2,0,5]
  invFun := ![4,1,3,0,2,5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm399 : Equiv.Perm (Fin 6) where
  toFun := ![3,1,4,2,5,0]
  invFun := ![5,1,3,0,2,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm400 : Equiv.Perm (Fin 6) where
  toFun := ![3,1,4,5,0,2]
  invFun := ![4,1,5,0,2,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm401 : Equiv.Perm (Fin 6) where
  toFun := ![3,1,4,5,2,0]
  invFun := ![5,1,4,0,2,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm402 : Equiv.Perm (Fin 6) where
  toFun := ![3,1,5,0,2,4]
  invFun := ![3,1,4,0,5,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm403 : Equiv.Perm (Fin 6) where
  toFun := ![3,1,5,0,4,2]
  invFun := ![3,1,5,0,4,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm404 : Equiv.Perm (Fin 6) where
  toFun := ![3,1,5,2,0,4]
  invFun := ![4,1,3,0,5,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm405 : Equiv.Perm (Fin 6) where
  toFun := ![3,1,5,2,4,0]
  invFun := ![5,1,3,0,4,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm406 : Equiv.Perm (Fin 6) where
  toFun := ![3,1,5,4,0,2]
  invFun := ![4,1,5,0,3,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm407 : Equiv.Perm (Fin 6) where
  toFun := ![3,1,5,4,2,0]
  invFun := ![5,1,4,0,3,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm408 : Equiv.Perm (Fin 6) where
  toFun := ![3,2,0,1,4,5]
  invFun := ![2,3,1,0,4,5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm409 : Equiv.Perm (Fin 6) where
  toFun := ![3,2,0,1,5,4]
  invFun := ![2,3,1,0,5,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm410 : Equiv.Perm (Fin 6) where
  toFun := ![3,2,0,4,1,5]
  invFun := ![2,4,1,0,3,5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm411 : Equiv.Perm (Fin 6) where
  toFun := ![3,2,0,4,5,1]
  invFun := ![2,5,1,0,3,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm412 : Equiv.Perm (Fin 6) where
  toFun := ![3,2,0,5,1,4]
  invFun := ![2,4,1,0,5,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm413 : Equiv.Perm (Fin 6) where
  toFun := ![3,2,0,5,4,1]
  invFun := ![2,5,1,0,4,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm414 : Equiv.Perm (Fin 6) where
  toFun := ![3,2,1,0,4,5]
  invFun := ![3,2,1,0,4,5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm415 : Equiv.Perm (Fin 6) where
  toFun := ![3,2,1,0,5,4]
  invFun := ![3,2,1,0,5,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm416 : Equiv.Perm (Fin 6) where
  toFun := ![3,2,1,4,0,5]
  invFun := ![4,2,1,0,3,5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm417 : Equiv.Perm (Fin 6) where
  toFun := ![3,2,1,4,5,0]
  invFun := ![5,2,1,0,3,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm418 : Equiv.Perm (Fin 6) where
  toFun := ![3,2,1,5,0,4]
  invFun := ![4,2,1,0,5,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm419 : Equiv.Perm (Fin 6) where
  toFun := ![3,2,1,5,4,0]
  invFun := ![5,2,1,0,4,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm420 : Equiv.Perm (Fin 6) where
  toFun := ![3,2,4,0,1,5]
  invFun := ![3,4,1,0,2,5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm421 : Equiv.Perm (Fin 6) where
  toFun := ![3,2,4,0,5,1]
  invFun := ![3,5,1,0,2,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm422 : Equiv.Perm (Fin 6) where
  toFun := ![3,2,4,1,0,5]
  invFun := ![4,3,1,0,2,5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm423 : Equiv.Perm (Fin 6) where
  toFun := ![3,2,4,1,5,0]
  invFun := ![5,3,1,0,2,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm424 : Equiv.Perm (Fin 6) where
  toFun := ![3,2,4,5,0,1]
  invFun := ![4,5,1,0,2,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm425 : Equiv.Perm (Fin 6) where
  toFun := ![3,2,4,5,1,0]
  invFun := ![5,4,1,0,2,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm426 : Equiv.Perm (Fin 6) where
  toFun := ![3,2,5,0,1,4]
  invFun := ![3,4,1,0,5,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm427 : Equiv.Perm (Fin 6) where
  toFun := ![3,2,5,0,4,1]
  invFun := ![3,5,1,0,4,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm428 : Equiv.Perm (Fin 6) where
  toFun := ![3,2,5,1,0,4]
  invFun := ![4,3,1,0,5,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm429 : Equiv.Perm (Fin 6) where
  toFun := ![3,2,5,1,4,0]
  invFun := ![5,3,1,0,4,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm430 : Equiv.Perm (Fin 6) where
  toFun := ![3,2,5,4,0,1]
  invFun := ![4,5,1,0,3,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm431 : Equiv.Perm (Fin 6) where
  toFun := ![3,2,5,4,1,0]
  invFun := ![5,4,1,0,3,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm432 : Equiv.Perm (Fin 6) where
  toFun := ![3,4,0,1,2,5]
  invFun := ![2,3,4,0,1,5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm433 : Equiv.Perm (Fin 6) where
  toFun := ![3,4,0,1,5,2]
  invFun := ![2,3,5,0,1,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm434 : Equiv.Perm (Fin 6) where
  toFun := ![3,4,0,2,1,5]
  invFun := ![2,4,3,0,1,5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm435 : Equiv.Perm (Fin 6) where
  toFun := ![3,4,0,2,5,1]
  invFun := ![2,5,3,0,1,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm436 : Equiv.Perm (Fin 6) where
  toFun := ![3,4,0,5,1,2]
  invFun := ![2,4,5,0,1,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm437 : Equiv.Perm (Fin 6) where
  toFun := ![3,4,0,5,2,1]
  invFun := ![2,5,4,0,1,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm438 : Equiv.Perm (Fin 6) where
  toFun := ![3,4,1,0,2,5]
  invFun := ![3,2,4,0,1,5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm439 : Equiv.Perm (Fin 6) where
  toFun := ![3,4,1,0,5,2]
  invFun := ![3,2,5,0,1,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm440 : Equiv.Perm (Fin 6) where
  toFun := ![3,4,1,2,0,5]
  invFun := ![4,2,3,0,1,5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm441 : Equiv.Perm (Fin 6) where
  toFun := ![3,4,1,2,5,0]
  invFun := ![5,2,3,0,1,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm442 : Equiv.Perm (Fin 6) where
  toFun := ![3,4,1,5,0,2]
  invFun := ![4,2,5,0,1,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm443 : Equiv.Perm (Fin 6) where
  toFun := ![3,4,1,5,2,0]
  invFun := ![5,2,4,0,1,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm444 : Equiv.Perm (Fin 6) where
  toFun := ![3,4,2,0,1,5]
  invFun := ![3,4,2,0,1,5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm445 : Equiv.Perm (Fin 6) where
  toFun := ![3,4,2,0,5,1]
  invFun := ![3,5,2,0,1,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm446 : Equiv.Perm (Fin 6) where
  toFun := ![3,4,2,1,0,5]
  invFun := ![4,3,2,0,1,5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm447 : Equiv.Perm (Fin 6) where
  toFun := ![3,4,2,1,5,0]
  invFun := ![5,3,2,0,1,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm448 : Equiv.Perm (Fin 6) where
  toFun := ![3,4,2,5,0,1]
  invFun := ![4,5,2,0,1,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm449 : Equiv.Perm (Fin 6) where
  toFun := ![3,4,2,5,1,0]
  invFun := ![5,4,2,0,1,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm450 : Equiv.Perm (Fin 6) where
  toFun := ![3,4,5,0,1,2]
  invFun := ![3,4,5,0,1,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm451 : Equiv.Perm (Fin 6) where
  toFun := ![3,4,5,0,2,1]
  invFun := ![3,5,4,0,1,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm452 : Equiv.Perm (Fin 6) where
  toFun := ![3,4,5,1,0,2]
  invFun := ![4,3,5,0,1,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm453 : Equiv.Perm (Fin 6) where
  toFun := ![3,4,5,1,2,0]
  invFun := ![5,3,4,0,1,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm454 : Equiv.Perm (Fin 6) where
  toFun := ![3,4,5,2,0,1]
  invFun := ![4,5,3,0,1,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm455 : Equiv.Perm (Fin 6) where
  toFun := ![3,4,5,2,1,0]
  invFun := ![5,4,3,0,1,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm456 : Equiv.Perm (Fin 6) where
  toFun := ![3,5,0,1,2,4]
  invFun := ![2,3,4,0,5,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm457 : Equiv.Perm (Fin 6) where
  toFun := ![3,5,0,1,4,2]
  invFun := ![2,3,5,0,4,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm458 : Equiv.Perm (Fin 6) where
  toFun := ![3,5,0,2,1,4]
  invFun := ![2,4,3,0,5,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm459 : Equiv.Perm (Fin 6) where
  toFun := ![3,5,0,2,4,1]
  invFun := ![2,5,3,0,4,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm460 : Equiv.Perm (Fin 6) where
  toFun := ![3,5,0,4,1,2]
  invFun := ![2,4,5,0,3,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm461 : Equiv.Perm (Fin 6) where
  toFun := ![3,5,0,4,2,1]
  invFun := ![2,5,4,0,3,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm462 : Equiv.Perm (Fin 6) where
  toFun := ![3,5,1,0,2,4]
  invFun := ![3,2,4,0,5,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm463 : Equiv.Perm (Fin 6) where
  toFun := ![3,5,1,0,4,2]
  invFun := ![3,2,5,0,4,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm464 : Equiv.Perm (Fin 6) where
  toFun := ![3,5,1,2,0,4]
  invFun := ![4,2,3,0,5,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm465 : Equiv.Perm (Fin 6) where
  toFun := ![3,5,1,2,4,0]
  invFun := ![5,2,3,0,4,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm466 : Equiv.Perm (Fin 6) where
  toFun := ![3,5,1,4,0,2]
  invFun := ![4,2,5,0,3,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm467 : Equiv.Perm (Fin 6) where
  toFun := ![3,5,1,4,2,0]
  invFun := ![5,2,4,0,3,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm468 : Equiv.Perm (Fin 6) where
  toFun := ![3,5,2,0,1,4]
  invFun := ![3,4,2,0,5,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm469 : Equiv.Perm (Fin 6) where
  toFun := ![3,5,2,0,4,1]
  invFun := ![3,5,2,0,4,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm470 : Equiv.Perm (Fin 6) where
  toFun := ![3,5,2,1,0,4]
  invFun := ![4,3,2,0,5,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm471 : Equiv.Perm (Fin 6) where
  toFun := ![3,5,2,1,4,0]
  invFun := ![5,3,2,0,4,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm472 : Equiv.Perm (Fin 6) where
  toFun := ![3,5,2,4,0,1]
  invFun := ![4,5,2,0,3,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm473 : Equiv.Perm (Fin 6) where
  toFun := ![3,5,2,4,1,0]
  invFun := ![5,4,2,0,3,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm474 : Equiv.Perm (Fin 6) where
  toFun := ![3,5,4,0,1,2]
  invFun := ![3,4,5,0,2,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm475 : Equiv.Perm (Fin 6) where
  toFun := ![3,5,4,0,2,1]
  invFun := ![3,5,4,0,2,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm476 : Equiv.Perm (Fin 6) where
  toFun := ![3,5,4,1,0,2]
  invFun := ![4,3,5,0,2,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm477 : Equiv.Perm (Fin 6) where
  toFun := ![3,5,4,1,2,0]
  invFun := ![5,3,4,0,2,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm478 : Equiv.Perm (Fin 6) where
  toFun := ![3,5,4,2,0,1]
  invFun := ![4,5,3,0,2,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm479 : Equiv.Perm (Fin 6) where
  toFun := ![3,5,4,2,1,0]
  invFun := ![5,4,3,0,2,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm480 : Equiv.Perm (Fin 6) where
  toFun := ![4,0,1,2,3,5]
  invFun := ![1,2,3,4,0,5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm481 : Equiv.Perm (Fin 6) where
  toFun := ![4,0,1,2,5,3]
  invFun := ![1,2,3,5,0,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm482 : Equiv.Perm (Fin 6) where
  toFun := ![4,0,1,3,2,5]
  invFun := ![1,2,4,3,0,5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm483 : Equiv.Perm (Fin 6) where
  toFun := ![4,0,1,3,5,2]
  invFun := ![1,2,5,3,0,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm484 : Equiv.Perm (Fin 6) where
  toFun := ![4,0,1,5,2,3]
  invFun := ![1,2,4,5,0,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm485 : Equiv.Perm (Fin 6) where
  toFun := ![4,0,1,5,3,2]
  invFun := ![1,2,5,4,0,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm486 : Equiv.Perm (Fin 6) where
  toFun := ![4,0,2,1,3,5]
  invFun := ![1,3,2,4,0,5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm487 : Equiv.Perm (Fin 6) where
  toFun := ![4,0,2,1,5,3]
  invFun := ![1,3,2,5,0,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm488 : Equiv.Perm (Fin 6) where
  toFun := ![4,0,2,3,1,5]
  invFun := ![1,4,2,3,0,5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm489 : Equiv.Perm (Fin 6) where
  toFun := ![4,0,2,3,5,1]
  invFun := ![1,5,2,3,0,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm490 : Equiv.Perm (Fin 6) where
  toFun := ![4,0,2,5,1,3]
  invFun := ![1,4,2,5,0,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm491 : Equiv.Perm (Fin 6) where
  toFun := ![4,0,2,5,3,1]
  invFun := ![1,5,2,4,0,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm492 : Equiv.Perm (Fin 6) where
  toFun := ![4,0,3,1,2,5]
  invFun := ![1,3,4,2,0,5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm493 : Equiv.Perm (Fin 6) where
  toFun := ![4,0,3,1,5,2]
  invFun := ![1,3,5,2,0,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm494 : Equiv.Perm (Fin 6) where
  toFun := ![4,0,3,2,1,5]
  invFun := ![1,4,3,2,0,5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm495 : Equiv.Perm (Fin 6) where
  toFun := ![4,0,3,2,5,1]
  invFun := ![1,5,3,2,0,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm496 : Equiv.Perm (Fin 6) where
  toFun := ![4,0,3,5,1,2]
  invFun := ![1,4,5,2,0,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm497 : Equiv.Perm (Fin 6) where
  toFun := ![4,0,3,5,2,1]
  invFun := ![1,5,4,2,0,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm498 : Equiv.Perm (Fin 6) where
  toFun := ![4,0,5,1,2,3]
  invFun := ![1,3,4,5,0,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm499 : Equiv.Perm (Fin 6) where
  toFun := ![4,0,5,1,3,2]
  invFun := ![1,3,5,4,0,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm500 : Equiv.Perm (Fin 6) where
  toFun := ![4,0,5,2,1,3]
  invFun := ![1,4,3,5,0,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm501 : Equiv.Perm (Fin 6) where
  toFun := ![4,0,5,2,3,1]
  invFun := ![1,5,3,4,0,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm502 : Equiv.Perm (Fin 6) where
  toFun := ![4,0,5,3,1,2]
  invFun := ![1,4,5,3,0,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm503 : Equiv.Perm (Fin 6) where
  toFun := ![4,0,5,3,2,1]
  invFun := ![1,5,4,3,0,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm504 : Equiv.Perm (Fin 6) where
  toFun := ![4,1,0,2,3,5]
  invFun := ![2,1,3,4,0,5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm505 : Equiv.Perm (Fin 6) where
  toFun := ![4,1,0,2,5,3]
  invFun := ![2,1,3,5,0,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm506 : Equiv.Perm (Fin 6) where
  toFun := ![4,1,0,3,2,5]
  invFun := ![2,1,4,3,0,5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm507 : Equiv.Perm (Fin 6) where
  toFun := ![4,1,0,3,5,2]
  invFun := ![2,1,5,3,0,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm508 : Equiv.Perm (Fin 6) where
  toFun := ![4,1,0,5,2,3]
  invFun := ![2,1,4,5,0,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm509 : Equiv.Perm (Fin 6) where
  toFun := ![4,1,0,5,3,2]
  invFun := ![2,1,5,4,0,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm510 : Equiv.Perm (Fin 6) where
  toFun := ![4,1,2,0,3,5]
  invFun := ![3,1,2,4,0,5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm511 : Equiv.Perm (Fin 6) where
  toFun := ![4,1,2,0,5,3]
  invFun := ![3,1,2,5,0,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm512 : Equiv.Perm (Fin 6) where
  toFun := ![4,1,2,3,0,5]
  invFun := ![4,1,2,3,0,5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm513 : Equiv.Perm (Fin 6) where
  toFun := ![4,1,2,3,5,0]
  invFun := ![5,1,2,3,0,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm514 : Equiv.Perm (Fin 6) where
  toFun := ![4,1,2,5,0,3]
  invFun := ![4,1,2,5,0,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm515 : Equiv.Perm (Fin 6) where
  toFun := ![4,1,2,5,3,0]
  invFun := ![5,1,2,4,0,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm516 : Equiv.Perm (Fin 6) where
  toFun := ![4,1,3,0,2,5]
  invFun := ![3,1,4,2,0,5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm517 : Equiv.Perm (Fin 6) where
  toFun := ![4,1,3,0,5,2]
  invFun := ![3,1,5,2,0,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm518 : Equiv.Perm (Fin 6) where
  toFun := ![4,1,3,2,0,5]
  invFun := ![4,1,3,2,0,5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm519 : Equiv.Perm (Fin 6) where
  toFun := ![4,1,3,2,5,0]
  invFun := ![5,1,3,2,0,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm520 : Equiv.Perm (Fin 6) where
  toFun := ![4,1,3,5,0,2]
  invFun := ![4,1,5,2,0,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm521 : Equiv.Perm (Fin 6) where
  toFun := ![4,1,3,5,2,0]
  invFun := ![5,1,4,2,0,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm522 : Equiv.Perm (Fin 6) where
  toFun := ![4,1,5,0,2,3]
  invFun := ![3,1,4,5,0,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm523 : Equiv.Perm (Fin 6) where
  toFun := ![4,1,5,0,3,2]
  invFun := ![3,1,5,4,0,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm524 : Equiv.Perm (Fin 6) where
  toFun := ![4,1,5,2,0,3]
  invFun := ![4,1,3,5,0,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm525 : Equiv.Perm (Fin 6) where
  toFun := ![4,1,5,2,3,0]
  invFun := ![5,1,3,4,0,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm526 : Equiv.Perm (Fin 6) where
  toFun := ![4,1,5,3,0,2]
  invFun := ![4,1,5,3,0,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm527 : Equiv.Perm (Fin 6) where
  toFun := ![4,1,5,3,2,0]
  invFun := ![5,1,4,3,0,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm528 : Equiv.Perm (Fin 6) where
  toFun := ![4,2,0,1,3,5]
  invFun := ![2,3,1,4,0,5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm529 : Equiv.Perm (Fin 6) where
  toFun := ![4,2,0,1,5,3]
  invFun := ![2,3,1,5,0,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm530 : Equiv.Perm (Fin 6) where
  toFun := ![4,2,0,3,1,5]
  invFun := ![2,4,1,3,0,5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm531 : Equiv.Perm (Fin 6) where
  toFun := ![4,2,0,3,5,1]
  invFun := ![2,5,1,3,0,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm532 : Equiv.Perm (Fin 6) where
  toFun := ![4,2,0,5,1,3]
  invFun := ![2,4,1,5,0,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm533 : Equiv.Perm (Fin 6) where
  toFun := ![4,2,0,5,3,1]
  invFun := ![2,5,1,4,0,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm534 : Equiv.Perm (Fin 6) where
  toFun := ![4,2,1,0,3,5]
  invFun := ![3,2,1,4,0,5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm535 : Equiv.Perm (Fin 6) where
  toFun := ![4,2,1,0,5,3]
  invFun := ![3,2,1,5,0,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm536 : Equiv.Perm (Fin 6) where
  toFun := ![4,2,1,3,0,5]
  invFun := ![4,2,1,3,0,5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm537 : Equiv.Perm (Fin 6) where
  toFun := ![4,2,1,3,5,0]
  invFun := ![5,2,1,3,0,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm538 : Equiv.Perm (Fin 6) where
  toFun := ![4,2,1,5,0,3]
  invFun := ![4,2,1,5,0,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm539 : Equiv.Perm (Fin 6) where
  toFun := ![4,2,1,5,3,0]
  invFun := ![5,2,1,4,0,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm540 : Equiv.Perm (Fin 6) where
  toFun := ![4,2,3,0,1,5]
  invFun := ![3,4,1,2,0,5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm541 : Equiv.Perm (Fin 6) where
  toFun := ![4,2,3,0,5,1]
  invFun := ![3,5,1,2,0,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm542 : Equiv.Perm (Fin 6) where
  toFun := ![4,2,3,1,0,5]
  invFun := ![4,3,1,2,0,5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm543 : Equiv.Perm (Fin 6) where
  toFun := ![4,2,3,1,5,0]
  invFun := ![5,3,1,2,0,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm544 : Equiv.Perm (Fin 6) where
  toFun := ![4,2,3,5,0,1]
  invFun := ![4,5,1,2,0,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm545 : Equiv.Perm (Fin 6) where
  toFun := ![4,2,3,5,1,0]
  invFun := ![5,4,1,2,0,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm546 : Equiv.Perm (Fin 6) where
  toFun := ![4,2,5,0,1,3]
  invFun := ![3,4,1,5,0,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm547 : Equiv.Perm (Fin 6) where
  toFun := ![4,2,5,0,3,1]
  invFun := ![3,5,1,4,0,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm548 : Equiv.Perm (Fin 6) where
  toFun := ![4,2,5,1,0,3]
  invFun := ![4,3,1,5,0,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm549 : Equiv.Perm (Fin 6) where
  toFun := ![4,2,5,1,3,0]
  invFun := ![5,3,1,4,0,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm550 : Equiv.Perm (Fin 6) where
  toFun := ![4,2,5,3,0,1]
  invFun := ![4,5,1,3,0,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm551 : Equiv.Perm (Fin 6) where
  toFun := ![4,2,5,3,1,0]
  invFun := ![5,4,1,3,0,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm552 : Equiv.Perm (Fin 6) where
  toFun := ![4,3,0,1,2,5]
  invFun := ![2,3,4,1,0,5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm553 : Equiv.Perm (Fin 6) where
  toFun := ![4,3,0,1,5,2]
  invFun := ![2,3,5,1,0,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm554 : Equiv.Perm (Fin 6) where
  toFun := ![4,3,0,2,1,5]
  invFun := ![2,4,3,1,0,5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm555 : Equiv.Perm (Fin 6) where
  toFun := ![4,3,0,2,5,1]
  invFun := ![2,5,3,1,0,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm556 : Equiv.Perm (Fin 6) where
  toFun := ![4,3,0,5,1,2]
  invFun := ![2,4,5,1,0,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm557 : Equiv.Perm (Fin 6) where
  toFun := ![4,3,0,5,2,1]
  invFun := ![2,5,4,1,0,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm558 : Equiv.Perm (Fin 6) where
  toFun := ![4,3,1,0,2,5]
  invFun := ![3,2,4,1,0,5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm559 : Equiv.Perm (Fin 6) where
  toFun := ![4,3,1,0,5,2]
  invFun := ![3,2,5,1,0,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm560 : Equiv.Perm (Fin 6) where
  toFun := ![4,3,1,2,0,5]
  invFun := ![4,2,3,1,0,5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm561 : Equiv.Perm (Fin 6) where
  toFun := ![4,3,1,2,5,0]
  invFun := ![5,2,3,1,0,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm562 : Equiv.Perm (Fin 6) where
  toFun := ![4,3,1,5,0,2]
  invFun := ![4,2,5,1,0,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm563 : Equiv.Perm (Fin 6) where
  toFun := ![4,3,1,5,2,0]
  invFun := ![5,2,4,1,0,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm564 : Equiv.Perm (Fin 6) where
  toFun := ![4,3,2,0,1,5]
  invFun := ![3,4,2,1,0,5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm565 : Equiv.Perm (Fin 6) where
  toFun := ![4,3,2,0,5,1]
  invFun := ![3,5,2,1,0,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm566 : Equiv.Perm (Fin 6) where
  toFun := ![4,3,2,1,0,5]
  invFun := ![4,3,2,1,0,5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm567 : Equiv.Perm (Fin 6) where
  toFun := ![4,3,2,1,5,0]
  invFun := ![5,3,2,1,0,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm568 : Equiv.Perm (Fin 6) where
  toFun := ![4,3,2,5,0,1]
  invFun := ![4,5,2,1,0,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm569 : Equiv.Perm (Fin 6) where
  toFun := ![4,3,2,5,1,0]
  invFun := ![5,4,2,1,0,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm570 : Equiv.Perm (Fin 6) where
  toFun := ![4,3,5,0,1,2]
  invFun := ![3,4,5,1,0,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm571 : Equiv.Perm (Fin 6) where
  toFun := ![4,3,5,0,2,1]
  invFun := ![3,5,4,1,0,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm572 : Equiv.Perm (Fin 6) where
  toFun := ![4,3,5,1,0,2]
  invFun := ![4,3,5,1,0,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm573 : Equiv.Perm (Fin 6) where
  toFun := ![4,3,5,1,2,0]
  invFun := ![5,3,4,1,0,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm574 : Equiv.Perm (Fin 6) where
  toFun := ![4,3,5,2,0,1]
  invFun := ![4,5,3,1,0,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm575 : Equiv.Perm (Fin 6) where
  toFun := ![4,3,5,2,1,0]
  invFun := ![5,4,3,1,0,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm576 : Equiv.Perm (Fin 6) where
  toFun := ![4,5,0,1,2,3]
  invFun := ![2,3,4,5,0,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm577 : Equiv.Perm (Fin 6) where
  toFun := ![4,5,0,1,3,2]
  invFun := ![2,3,5,4,0,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm578 : Equiv.Perm (Fin 6) where
  toFun := ![4,5,0,2,1,3]
  invFun := ![2,4,3,5,0,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm579 : Equiv.Perm (Fin 6) where
  toFun := ![4,5,0,2,3,1]
  invFun := ![2,5,3,4,0,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm580 : Equiv.Perm (Fin 6) where
  toFun := ![4,5,0,3,1,2]
  invFun := ![2,4,5,3,0,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm581 : Equiv.Perm (Fin 6) where
  toFun := ![4,5,0,3,2,1]
  invFun := ![2,5,4,3,0,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm582 : Equiv.Perm (Fin 6) where
  toFun := ![4,5,1,0,2,3]
  invFun := ![3,2,4,5,0,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm583 : Equiv.Perm (Fin 6) where
  toFun := ![4,5,1,0,3,2]
  invFun := ![3,2,5,4,0,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm584 : Equiv.Perm (Fin 6) where
  toFun := ![4,5,1,2,0,3]
  invFun := ![4,2,3,5,0,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm585 : Equiv.Perm (Fin 6) where
  toFun := ![4,5,1,2,3,0]
  invFun := ![5,2,3,4,0,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm586 : Equiv.Perm (Fin 6) where
  toFun := ![4,5,1,3,0,2]
  invFun := ![4,2,5,3,0,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm587 : Equiv.Perm (Fin 6) where
  toFun := ![4,5,1,3,2,0]
  invFun := ![5,2,4,3,0,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm588 : Equiv.Perm (Fin 6) where
  toFun := ![4,5,2,0,1,3]
  invFun := ![3,4,2,5,0,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm589 : Equiv.Perm (Fin 6) where
  toFun := ![4,5,2,0,3,1]
  invFun := ![3,5,2,4,0,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm590 : Equiv.Perm (Fin 6) where
  toFun := ![4,5,2,1,0,3]
  invFun := ![4,3,2,5,0,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm591 : Equiv.Perm (Fin 6) where
  toFun := ![4,5,2,1,3,0]
  invFun := ![5,3,2,4,0,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm592 : Equiv.Perm (Fin 6) where
  toFun := ![4,5,2,3,0,1]
  invFun := ![4,5,2,3,0,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm593 : Equiv.Perm (Fin 6) where
  toFun := ![4,5,2,3,1,0]
  invFun := ![5,4,2,3,0,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm594 : Equiv.Perm (Fin 6) where
  toFun := ![4,5,3,0,1,2]
  invFun := ![3,4,5,2,0,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm595 : Equiv.Perm (Fin 6) where
  toFun := ![4,5,3,0,2,1]
  invFun := ![3,5,4,2,0,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm596 : Equiv.Perm (Fin 6) where
  toFun := ![4,5,3,1,0,2]
  invFun := ![4,3,5,2,0,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm597 : Equiv.Perm (Fin 6) where
  toFun := ![4,5,3,1,2,0]
  invFun := ![5,3,4,2,0,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm598 : Equiv.Perm (Fin 6) where
  toFun := ![4,5,3,2,0,1]
  invFun := ![4,5,3,2,0,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm599 : Equiv.Perm (Fin 6) where
  toFun := ![4,5,3,2,1,0]
  invFun := ![5,4,3,2,0,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm600 : Equiv.Perm (Fin 6) where
  toFun := ![5,0,1,2,3,4]
  invFun := ![1,2,3,4,5,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm601 : Equiv.Perm (Fin 6) where
  toFun := ![5,0,1,2,4,3]
  invFun := ![1,2,3,5,4,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm602 : Equiv.Perm (Fin 6) where
  toFun := ![5,0,1,3,2,4]
  invFun := ![1,2,4,3,5,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm603 : Equiv.Perm (Fin 6) where
  toFun := ![5,0,1,3,4,2]
  invFun := ![1,2,5,3,4,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm604 : Equiv.Perm (Fin 6) where
  toFun := ![5,0,1,4,2,3]
  invFun := ![1,2,4,5,3,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm605 : Equiv.Perm (Fin 6) where
  toFun := ![5,0,1,4,3,2]
  invFun := ![1,2,5,4,3,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm606 : Equiv.Perm (Fin 6) where
  toFun := ![5,0,2,1,3,4]
  invFun := ![1,3,2,4,5,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm607 : Equiv.Perm (Fin 6) where
  toFun := ![5,0,2,1,4,3]
  invFun := ![1,3,2,5,4,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm608 : Equiv.Perm (Fin 6) where
  toFun := ![5,0,2,3,1,4]
  invFun := ![1,4,2,3,5,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm609 : Equiv.Perm (Fin 6) where
  toFun := ![5,0,2,3,4,1]
  invFun := ![1,5,2,3,4,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm610 : Equiv.Perm (Fin 6) where
  toFun := ![5,0,2,4,1,3]
  invFun := ![1,4,2,5,3,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm611 : Equiv.Perm (Fin 6) where
  toFun := ![5,0,2,4,3,1]
  invFun := ![1,5,2,4,3,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm612 : Equiv.Perm (Fin 6) where
  toFun := ![5,0,3,1,2,4]
  invFun := ![1,3,4,2,5,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm613 : Equiv.Perm (Fin 6) where
  toFun := ![5,0,3,1,4,2]
  invFun := ![1,3,5,2,4,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm614 : Equiv.Perm (Fin 6) where
  toFun := ![5,0,3,2,1,4]
  invFun := ![1,4,3,2,5,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm615 : Equiv.Perm (Fin 6) where
  toFun := ![5,0,3,2,4,1]
  invFun := ![1,5,3,2,4,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm616 : Equiv.Perm (Fin 6) where
  toFun := ![5,0,3,4,1,2]
  invFun := ![1,4,5,2,3,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm617 : Equiv.Perm (Fin 6) where
  toFun := ![5,0,3,4,2,1]
  invFun := ![1,5,4,2,3,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm618 : Equiv.Perm (Fin 6) where
  toFun := ![5,0,4,1,2,3]
  invFun := ![1,3,4,5,2,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm619 : Equiv.Perm (Fin 6) where
  toFun := ![5,0,4,1,3,2]
  invFun := ![1,3,5,4,2,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm620 : Equiv.Perm (Fin 6) where
  toFun := ![5,0,4,2,1,3]
  invFun := ![1,4,3,5,2,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm621 : Equiv.Perm (Fin 6) where
  toFun := ![5,0,4,2,3,1]
  invFun := ![1,5,3,4,2,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm622 : Equiv.Perm (Fin 6) where
  toFun := ![5,0,4,3,1,2]
  invFun := ![1,4,5,3,2,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm623 : Equiv.Perm (Fin 6) where
  toFun := ![5,0,4,3,2,1]
  invFun := ![1,5,4,3,2,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm624 : Equiv.Perm (Fin 6) where
  toFun := ![5,1,0,2,3,4]
  invFun := ![2,1,3,4,5,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm625 : Equiv.Perm (Fin 6) where
  toFun := ![5,1,0,2,4,3]
  invFun := ![2,1,3,5,4,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm626 : Equiv.Perm (Fin 6) where
  toFun := ![5,1,0,3,2,4]
  invFun := ![2,1,4,3,5,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm627 : Equiv.Perm (Fin 6) where
  toFun := ![5,1,0,3,4,2]
  invFun := ![2,1,5,3,4,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm628 : Equiv.Perm (Fin 6) where
  toFun := ![5,1,0,4,2,3]
  invFun := ![2,1,4,5,3,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm629 : Equiv.Perm (Fin 6) where
  toFun := ![5,1,0,4,3,2]
  invFun := ![2,1,5,4,3,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm630 : Equiv.Perm (Fin 6) where
  toFun := ![5,1,2,0,3,4]
  invFun := ![3,1,2,4,5,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm631 : Equiv.Perm (Fin 6) where
  toFun := ![5,1,2,0,4,3]
  invFun := ![3,1,2,5,4,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm632 : Equiv.Perm (Fin 6) where
  toFun := ![5,1,2,3,0,4]
  invFun := ![4,1,2,3,5,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm633 : Equiv.Perm (Fin 6) where
  toFun := ![5,1,2,3,4,0]
  invFun := ![5,1,2,3,4,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm634 : Equiv.Perm (Fin 6) where
  toFun := ![5,1,2,4,0,3]
  invFun := ![4,1,2,5,3,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm635 : Equiv.Perm (Fin 6) where
  toFun := ![5,1,2,4,3,0]
  invFun := ![5,1,2,4,3,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm636 : Equiv.Perm (Fin 6) where
  toFun := ![5,1,3,0,2,4]
  invFun := ![3,1,4,2,5,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm637 : Equiv.Perm (Fin 6) where
  toFun := ![5,1,3,0,4,2]
  invFun := ![3,1,5,2,4,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm638 : Equiv.Perm (Fin 6) where
  toFun := ![5,1,3,2,0,4]
  invFun := ![4,1,3,2,5,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm639 : Equiv.Perm (Fin 6) where
  toFun := ![5,1,3,2,4,0]
  invFun := ![5,1,3,2,4,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm640 : Equiv.Perm (Fin 6) where
  toFun := ![5,1,3,4,0,2]
  invFun := ![4,1,5,2,3,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm641 : Equiv.Perm (Fin 6) where
  toFun := ![5,1,3,4,2,0]
  invFun := ![5,1,4,2,3,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm642 : Equiv.Perm (Fin 6) where
  toFun := ![5,1,4,0,2,3]
  invFun := ![3,1,4,5,2,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm643 : Equiv.Perm (Fin 6) where
  toFun := ![5,1,4,0,3,2]
  invFun := ![3,1,5,4,2,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm644 : Equiv.Perm (Fin 6) where
  toFun := ![5,1,4,2,0,3]
  invFun := ![4,1,3,5,2,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm645 : Equiv.Perm (Fin 6) where
  toFun := ![5,1,4,2,3,0]
  invFun := ![5,1,3,4,2,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm646 : Equiv.Perm (Fin 6) where
  toFun := ![5,1,4,3,0,2]
  invFun := ![4,1,5,3,2,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm647 : Equiv.Perm (Fin 6) where
  toFun := ![5,1,4,3,2,0]
  invFun := ![5,1,4,3,2,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm648 : Equiv.Perm (Fin 6) where
  toFun := ![5,2,0,1,3,4]
  invFun := ![2,3,1,4,5,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm649 : Equiv.Perm (Fin 6) where
  toFun := ![5,2,0,1,4,3]
  invFun := ![2,3,1,5,4,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm650 : Equiv.Perm (Fin 6) where
  toFun := ![5,2,0,3,1,4]
  invFun := ![2,4,1,3,5,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm651 : Equiv.Perm (Fin 6) where
  toFun := ![5,2,0,3,4,1]
  invFun := ![2,5,1,3,4,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm652 : Equiv.Perm (Fin 6) where
  toFun := ![5,2,0,4,1,3]
  invFun := ![2,4,1,5,3,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm653 : Equiv.Perm (Fin 6) where
  toFun := ![5,2,0,4,3,1]
  invFun := ![2,5,1,4,3,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm654 : Equiv.Perm (Fin 6) where
  toFun := ![5,2,1,0,3,4]
  invFun := ![3,2,1,4,5,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm655 : Equiv.Perm (Fin 6) where
  toFun := ![5,2,1,0,4,3]
  invFun := ![3,2,1,5,4,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm656 : Equiv.Perm (Fin 6) where
  toFun := ![5,2,1,3,0,4]
  invFun := ![4,2,1,3,5,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm657 : Equiv.Perm (Fin 6) where
  toFun := ![5,2,1,3,4,0]
  invFun := ![5,2,1,3,4,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm658 : Equiv.Perm (Fin 6) where
  toFun := ![5,2,1,4,0,3]
  invFun := ![4,2,1,5,3,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm659 : Equiv.Perm (Fin 6) where
  toFun := ![5,2,1,4,3,0]
  invFun := ![5,2,1,4,3,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm660 : Equiv.Perm (Fin 6) where
  toFun := ![5,2,3,0,1,4]
  invFun := ![3,4,1,2,5,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm661 : Equiv.Perm (Fin 6) where
  toFun := ![5,2,3,0,4,1]
  invFun := ![3,5,1,2,4,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm662 : Equiv.Perm (Fin 6) where
  toFun := ![5,2,3,1,0,4]
  invFun := ![4,3,1,2,5,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm663 : Equiv.Perm (Fin 6) where
  toFun := ![5,2,3,1,4,0]
  invFun := ![5,3,1,2,4,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm664 : Equiv.Perm (Fin 6) where
  toFun := ![5,2,3,4,0,1]
  invFun := ![4,5,1,2,3,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm665 : Equiv.Perm (Fin 6) where
  toFun := ![5,2,3,4,1,0]
  invFun := ![5,4,1,2,3,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm666 : Equiv.Perm (Fin 6) where
  toFun := ![5,2,4,0,1,3]
  invFun := ![3,4,1,5,2,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm667 : Equiv.Perm (Fin 6) where
  toFun := ![5,2,4,0,3,1]
  invFun := ![3,5,1,4,2,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm668 : Equiv.Perm (Fin 6) where
  toFun := ![5,2,4,1,0,3]
  invFun := ![4,3,1,5,2,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm669 : Equiv.Perm (Fin 6) where
  toFun := ![5,2,4,1,3,0]
  invFun := ![5,3,1,4,2,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm670 : Equiv.Perm (Fin 6) where
  toFun := ![5,2,4,3,0,1]
  invFun := ![4,5,1,3,2,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm671 : Equiv.Perm (Fin 6) where
  toFun := ![5,2,4,3,1,0]
  invFun := ![5,4,1,3,2,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm672 : Equiv.Perm (Fin 6) where
  toFun := ![5,3,0,1,2,4]
  invFun := ![2,3,4,1,5,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm673 : Equiv.Perm (Fin 6) where
  toFun := ![5,3,0,1,4,2]
  invFun := ![2,3,5,1,4,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm674 : Equiv.Perm (Fin 6) where
  toFun := ![5,3,0,2,1,4]
  invFun := ![2,4,3,1,5,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm675 : Equiv.Perm (Fin 6) where
  toFun := ![5,3,0,2,4,1]
  invFun := ![2,5,3,1,4,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm676 : Equiv.Perm (Fin 6) where
  toFun := ![5,3,0,4,1,2]
  invFun := ![2,4,5,1,3,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm677 : Equiv.Perm (Fin 6) where
  toFun := ![5,3,0,4,2,1]
  invFun := ![2,5,4,1,3,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm678 : Equiv.Perm (Fin 6) where
  toFun := ![5,3,1,0,2,4]
  invFun := ![3,2,4,1,5,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm679 : Equiv.Perm (Fin 6) where
  toFun := ![5,3,1,0,4,2]
  invFun := ![3,2,5,1,4,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm680 : Equiv.Perm (Fin 6) where
  toFun := ![5,3,1,2,0,4]
  invFun := ![4,2,3,1,5,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm681 : Equiv.Perm (Fin 6) where
  toFun := ![5,3,1,2,4,0]
  invFun := ![5,2,3,1,4,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm682 : Equiv.Perm (Fin 6) where
  toFun := ![5,3,1,4,0,2]
  invFun := ![4,2,5,1,3,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm683 : Equiv.Perm (Fin 6) where
  toFun := ![5,3,1,4,2,0]
  invFun := ![5,2,4,1,3,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm684 : Equiv.Perm (Fin 6) where
  toFun := ![5,3,2,0,1,4]
  invFun := ![3,4,2,1,5,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm685 : Equiv.Perm (Fin 6) where
  toFun := ![5,3,2,0,4,1]
  invFun := ![3,5,2,1,4,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm686 : Equiv.Perm (Fin 6) where
  toFun := ![5,3,2,1,0,4]
  invFun := ![4,3,2,1,5,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm687 : Equiv.Perm (Fin 6) where
  toFun := ![5,3,2,1,4,0]
  invFun := ![5,3,2,1,4,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm688 : Equiv.Perm (Fin 6) where
  toFun := ![5,3,2,4,0,1]
  invFun := ![4,5,2,1,3,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm689 : Equiv.Perm (Fin 6) where
  toFun := ![5,3,2,4,1,0]
  invFun := ![5,4,2,1,3,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm690 : Equiv.Perm (Fin 6) where
  toFun := ![5,3,4,0,1,2]
  invFun := ![3,4,5,1,2,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm691 : Equiv.Perm (Fin 6) where
  toFun := ![5,3,4,0,2,1]
  invFun := ![3,5,4,1,2,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm692 : Equiv.Perm (Fin 6) where
  toFun := ![5,3,4,1,0,2]
  invFun := ![4,3,5,1,2,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm693 : Equiv.Perm (Fin 6) where
  toFun := ![5,3,4,1,2,0]
  invFun := ![5,3,4,1,2,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm694 : Equiv.Perm (Fin 6) where
  toFun := ![5,3,4,2,0,1]
  invFun := ![4,5,3,1,2,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm695 : Equiv.Perm (Fin 6) where
  toFun := ![5,3,4,2,1,0]
  invFun := ![5,4,3,1,2,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm696 : Equiv.Perm (Fin 6) where
  toFun := ![5,4,0,1,2,3]
  invFun := ![2,3,4,5,1,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm697 : Equiv.Perm (Fin 6) where
  toFun := ![5,4,0,1,3,2]
  invFun := ![2,3,5,4,1,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm698 : Equiv.Perm (Fin 6) where
  toFun := ![5,4,0,2,1,3]
  invFun := ![2,4,3,5,1,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm699 : Equiv.Perm (Fin 6) where
  toFun := ![5,4,0,2,3,1]
  invFun := ![2,5,3,4,1,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm700 : Equiv.Perm (Fin 6) where
  toFun := ![5,4,0,3,1,2]
  invFun := ![2,4,5,3,1,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm701 : Equiv.Perm (Fin 6) where
  toFun := ![5,4,0,3,2,1]
  invFun := ![2,5,4,3,1,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm702 : Equiv.Perm (Fin 6) where
  toFun := ![5,4,1,0,2,3]
  invFun := ![3,2,4,5,1,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm703 : Equiv.Perm (Fin 6) where
  toFun := ![5,4,1,0,3,2]
  invFun := ![3,2,5,4,1,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm704 : Equiv.Perm (Fin 6) where
  toFun := ![5,4,1,2,0,3]
  invFun := ![4,2,3,5,1,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm705 : Equiv.Perm (Fin 6) where
  toFun := ![5,4,1,2,3,0]
  invFun := ![5,2,3,4,1,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm706 : Equiv.Perm (Fin 6) where
  toFun := ![5,4,1,3,0,2]
  invFun := ![4,2,5,3,1,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm707 : Equiv.Perm (Fin 6) where
  toFun := ![5,4,1,3,2,0]
  invFun := ![5,2,4,3,1,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm708 : Equiv.Perm (Fin 6) where
  toFun := ![5,4,2,0,1,3]
  invFun := ![3,4,2,5,1,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm709 : Equiv.Perm (Fin 6) where
  toFun := ![5,4,2,0,3,1]
  invFun := ![3,5,2,4,1,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm710 : Equiv.Perm (Fin 6) where
  toFun := ![5,4,2,1,0,3]
  invFun := ![4,3,2,5,1,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm711 : Equiv.Perm (Fin 6) where
  toFun := ![5,4,2,1,3,0]
  invFun := ![5,3,2,4,1,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm712 : Equiv.Perm (Fin 6) where
  toFun := ![5,4,2,3,0,1]
  invFun := ![4,5,2,3,1,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm713 : Equiv.Perm (Fin 6) where
  toFun := ![5,4,2,3,1,0]
  invFun := ![5,4,2,3,1,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm714 : Equiv.Perm (Fin 6) where
  toFun := ![5,4,3,0,1,2]
  invFun := ![3,4,5,2,1,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm715 : Equiv.Perm (Fin 6) where
  toFun := ![5,4,3,0,2,1]
  invFun := ![3,5,4,2,1,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm716 : Equiv.Perm (Fin 6) where
  toFun := ![5,4,3,1,0,2]
  invFun := ![4,3,5,2,1,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm717 : Equiv.Perm (Fin 6) where
  toFun := ![5,4,3,1,2,0]
  invFun := ![5,3,4,2,1,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm718 : Equiv.Perm (Fin 6) where
  toFun := ![5,4,3,2,0,1]
  invFun := ![4,5,3,2,1,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm719 : Equiv.Perm (Fin 6) where
  toFun := ![5,4,3,2,1,0]
  invFun := ![5,4,3,2,1,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def asPermPart0 (k : ℕ) : Equiv.Perm (Fin 6) :=
  (if k < 16 then (if k < 8 then (if k < 4 then (if k < 2 then (if k < 1 then perm0 else perm1) else (if k < 3 then perm2 else perm3)) else (if k < 6 then (if k < 5 then perm4 else perm5) else (if k < 7 then perm6 else perm7))) else (if k < 12 then (if k < 10 then (if k < 9 then perm8 else perm9) else (if k < 11 then perm10 else perm11)) else (if k < 14 then (if k < 13 then perm12 else perm13) else (if k < 15 then perm14 else perm15)))) else (if k < 24 then (if k < 20 then (if k < 18 then (if k < 17 then perm16 else perm17) else (if k < 19 then perm18 else perm19)) else (if k < 22 then (if k < 21 then perm20 else perm21) else (if k < 23 then perm22 else perm23))) else (if k < 28 then (if k < 26 then (if k < 25 then perm24 else perm25) else (if k < 27 then perm26 else perm27)) else (if k < 30 then (if k < 29 then perm28 else perm29) else (if k < 31 then perm30 else perm31)))))

private def asPermPart1 (k : ℕ) : Equiv.Perm (Fin 6) :=
  (if k < 48 then (if k < 40 then (if k < 36 then (if k < 34 then (if k < 33 then perm32 else perm33) else (if k < 35 then perm34 else perm35)) else (if k < 38 then (if k < 37 then perm36 else perm37) else (if k < 39 then perm38 else perm39))) else (if k < 44 then (if k < 42 then (if k < 41 then perm40 else perm41) else (if k < 43 then perm42 else perm43)) else (if k < 46 then (if k < 45 then perm44 else perm45) else (if k < 47 then perm46 else perm47)))) else (if k < 56 then (if k < 52 then (if k < 50 then (if k < 49 then perm48 else perm49) else (if k < 51 then perm50 else perm51)) else (if k < 54 then (if k < 53 then perm52 else perm53) else (if k < 55 then perm54 else perm55))) else (if k < 60 then (if k < 58 then (if k < 57 then perm56 else perm57) else (if k < 59 then perm58 else perm59)) else (if k < 62 then (if k < 61 then perm60 else perm61) else (if k < 63 then perm62 else perm63)))))

private def asPermPart2 (k : ℕ) : Equiv.Perm (Fin 6) :=
  (if k < 80 then (if k < 72 then (if k < 68 then (if k < 66 then (if k < 65 then perm64 else perm65) else (if k < 67 then perm66 else perm67)) else (if k < 70 then (if k < 69 then perm68 else perm69) else (if k < 71 then perm70 else perm71))) else (if k < 76 then (if k < 74 then (if k < 73 then perm72 else perm73) else (if k < 75 then perm74 else perm75)) else (if k < 78 then (if k < 77 then perm76 else perm77) else (if k < 79 then perm78 else perm79)))) else (if k < 88 then (if k < 84 then (if k < 82 then (if k < 81 then perm80 else perm81) else (if k < 83 then perm82 else perm83)) else (if k < 86 then (if k < 85 then perm84 else perm85) else (if k < 87 then perm86 else perm87))) else (if k < 92 then (if k < 90 then (if k < 89 then perm88 else perm89) else (if k < 91 then perm90 else perm91)) else (if k < 94 then (if k < 93 then perm92 else perm93) else (if k < 95 then perm94 else perm95)))))

private def asPermPart3 (k : ℕ) : Equiv.Perm (Fin 6) :=
  (if k < 112 then (if k < 104 then (if k < 100 then (if k < 98 then (if k < 97 then perm96 else perm97) else (if k < 99 then perm98 else perm99)) else (if k < 102 then (if k < 101 then perm100 else perm101) else (if k < 103 then perm102 else perm103))) else (if k < 108 then (if k < 106 then (if k < 105 then perm104 else perm105) else (if k < 107 then perm106 else perm107)) else (if k < 110 then (if k < 109 then perm108 else perm109) else (if k < 111 then perm110 else perm111)))) else (if k < 120 then (if k < 116 then (if k < 114 then (if k < 113 then perm112 else perm113) else (if k < 115 then perm114 else perm115)) else (if k < 118 then (if k < 117 then perm116 else perm117) else (if k < 119 then perm118 else perm119))) else (if k < 124 then (if k < 122 then (if k < 121 then perm120 else perm121) else (if k < 123 then perm122 else perm123)) else (if k < 126 then (if k < 125 then perm124 else perm125) else (if k < 127 then perm126 else perm127)))))

private def asPermPart4 (k : ℕ) : Equiv.Perm (Fin 6) :=
  (if k < 144 then (if k < 136 then (if k < 132 then (if k < 130 then (if k < 129 then perm128 else perm129) else (if k < 131 then perm130 else perm131)) else (if k < 134 then (if k < 133 then perm132 else perm133) else (if k < 135 then perm134 else perm135))) else (if k < 140 then (if k < 138 then (if k < 137 then perm136 else perm137) else (if k < 139 then perm138 else perm139)) else (if k < 142 then (if k < 141 then perm140 else perm141) else (if k < 143 then perm142 else perm143)))) else (if k < 152 then (if k < 148 then (if k < 146 then (if k < 145 then perm144 else perm145) else (if k < 147 then perm146 else perm147)) else (if k < 150 then (if k < 149 then perm148 else perm149) else (if k < 151 then perm150 else perm151))) else (if k < 156 then (if k < 154 then (if k < 153 then perm152 else perm153) else (if k < 155 then perm154 else perm155)) else (if k < 158 then (if k < 157 then perm156 else perm157) else (if k < 159 then perm158 else perm159)))))

private def asPermPart5 (k : ℕ) : Equiv.Perm (Fin 6) :=
  (if k < 176 then (if k < 168 then (if k < 164 then (if k < 162 then (if k < 161 then perm160 else perm161) else (if k < 163 then perm162 else perm163)) else (if k < 166 then (if k < 165 then perm164 else perm165) else (if k < 167 then perm166 else perm167))) else (if k < 172 then (if k < 170 then (if k < 169 then perm168 else perm169) else (if k < 171 then perm170 else perm171)) else (if k < 174 then (if k < 173 then perm172 else perm173) else (if k < 175 then perm174 else perm175)))) else (if k < 184 then (if k < 180 then (if k < 178 then (if k < 177 then perm176 else perm177) else (if k < 179 then perm178 else perm179)) else (if k < 182 then (if k < 181 then perm180 else perm181) else (if k < 183 then perm182 else perm183))) else (if k < 188 then (if k < 186 then (if k < 185 then perm184 else perm185) else (if k < 187 then perm186 else perm187)) else (if k < 190 then (if k < 189 then perm188 else perm189) else (if k < 191 then perm190 else perm191)))))

private def asPermPart6 (k : ℕ) : Equiv.Perm (Fin 6) :=
  (if k < 208 then (if k < 200 then (if k < 196 then (if k < 194 then (if k < 193 then perm192 else perm193) else (if k < 195 then perm194 else perm195)) else (if k < 198 then (if k < 197 then perm196 else perm197) else (if k < 199 then perm198 else perm199))) else (if k < 204 then (if k < 202 then (if k < 201 then perm200 else perm201) else (if k < 203 then perm202 else perm203)) else (if k < 206 then (if k < 205 then perm204 else perm205) else (if k < 207 then perm206 else perm207)))) else (if k < 216 then (if k < 212 then (if k < 210 then (if k < 209 then perm208 else perm209) else (if k < 211 then perm210 else perm211)) else (if k < 214 then (if k < 213 then perm212 else perm213) else (if k < 215 then perm214 else perm215))) else (if k < 220 then (if k < 218 then (if k < 217 then perm216 else perm217) else (if k < 219 then perm218 else perm219)) else (if k < 222 then (if k < 221 then perm220 else perm221) else (if k < 223 then perm222 else perm223)))))

private def asPermPart7 (k : ℕ) : Equiv.Perm (Fin 6) :=
  (if k < 240 then (if k < 232 then (if k < 228 then (if k < 226 then (if k < 225 then perm224 else perm225) else (if k < 227 then perm226 else perm227)) else (if k < 230 then (if k < 229 then perm228 else perm229) else (if k < 231 then perm230 else perm231))) else (if k < 236 then (if k < 234 then (if k < 233 then perm232 else perm233) else (if k < 235 then perm234 else perm235)) else (if k < 238 then (if k < 237 then perm236 else perm237) else (if k < 239 then perm238 else perm239)))) else (if k < 248 then (if k < 244 then (if k < 242 then (if k < 241 then perm240 else perm241) else (if k < 243 then perm242 else perm243)) else (if k < 246 then (if k < 245 then perm244 else perm245) else (if k < 247 then perm246 else perm247))) else (if k < 252 then (if k < 250 then (if k < 249 then perm248 else perm249) else (if k < 251 then perm250 else perm251)) else (if k < 254 then (if k < 253 then perm252 else perm253) else (if k < 255 then perm254 else perm255)))))

private def asPermPart8 (k : ℕ) : Equiv.Perm (Fin 6) :=
  (if k < 272 then (if k < 264 then (if k < 260 then (if k < 258 then (if k < 257 then perm256 else perm257) else (if k < 259 then perm258 else perm259)) else (if k < 262 then (if k < 261 then perm260 else perm261) else (if k < 263 then perm262 else perm263))) else (if k < 268 then (if k < 266 then (if k < 265 then perm264 else perm265) else (if k < 267 then perm266 else perm267)) else (if k < 270 then (if k < 269 then perm268 else perm269) else (if k < 271 then perm270 else perm271)))) else (if k < 280 then (if k < 276 then (if k < 274 then (if k < 273 then perm272 else perm273) else (if k < 275 then perm274 else perm275)) else (if k < 278 then (if k < 277 then perm276 else perm277) else (if k < 279 then perm278 else perm279))) else (if k < 284 then (if k < 282 then (if k < 281 then perm280 else perm281) else (if k < 283 then perm282 else perm283)) else (if k < 286 then (if k < 285 then perm284 else perm285) else (if k < 287 then perm286 else perm287)))))

private def asPermPart9 (k : ℕ) : Equiv.Perm (Fin 6) :=
  (if k < 304 then (if k < 296 then (if k < 292 then (if k < 290 then (if k < 289 then perm288 else perm289) else (if k < 291 then perm290 else perm291)) else (if k < 294 then (if k < 293 then perm292 else perm293) else (if k < 295 then perm294 else perm295))) else (if k < 300 then (if k < 298 then (if k < 297 then perm296 else perm297) else (if k < 299 then perm298 else perm299)) else (if k < 302 then (if k < 301 then perm300 else perm301) else (if k < 303 then perm302 else perm303)))) else (if k < 312 then (if k < 308 then (if k < 306 then (if k < 305 then perm304 else perm305) else (if k < 307 then perm306 else perm307)) else (if k < 310 then (if k < 309 then perm308 else perm309) else (if k < 311 then perm310 else perm311))) else (if k < 316 then (if k < 314 then (if k < 313 then perm312 else perm313) else (if k < 315 then perm314 else perm315)) else (if k < 318 then (if k < 317 then perm316 else perm317) else (if k < 319 then perm318 else perm319)))))

private def asPermPart10 (k : ℕ) : Equiv.Perm (Fin 6) :=
  (if k < 336 then (if k < 328 then (if k < 324 then (if k < 322 then (if k < 321 then perm320 else perm321) else (if k < 323 then perm322 else perm323)) else (if k < 326 then (if k < 325 then perm324 else perm325) else (if k < 327 then perm326 else perm327))) else (if k < 332 then (if k < 330 then (if k < 329 then perm328 else perm329) else (if k < 331 then perm330 else perm331)) else (if k < 334 then (if k < 333 then perm332 else perm333) else (if k < 335 then perm334 else perm335)))) else (if k < 344 then (if k < 340 then (if k < 338 then (if k < 337 then perm336 else perm337) else (if k < 339 then perm338 else perm339)) else (if k < 342 then (if k < 341 then perm340 else perm341) else (if k < 343 then perm342 else perm343))) else (if k < 348 then (if k < 346 then (if k < 345 then perm344 else perm345) else (if k < 347 then perm346 else perm347)) else (if k < 350 then (if k < 349 then perm348 else perm349) else (if k < 351 then perm350 else perm351)))))

private def asPermPart11 (k : ℕ) : Equiv.Perm (Fin 6) :=
  (if k < 368 then (if k < 360 then (if k < 356 then (if k < 354 then (if k < 353 then perm352 else perm353) else (if k < 355 then perm354 else perm355)) else (if k < 358 then (if k < 357 then perm356 else perm357) else (if k < 359 then perm358 else perm359))) else (if k < 364 then (if k < 362 then (if k < 361 then perm360 else perm361) else (if k < 363 then perm362 else perm363)) else (if k < 366 then (if k < 365 then perm364 else perm365) else (if k < 367 then perm366 else perm367)))) else (if k < 376 then (if k < 372 then (if k < 370 then (if k < 369 then perm368 else perm369) else (if k < 371 then perm370 else perm371)) else (if k < 374 then (if k < 373 then perm372 else perm373) else (if k < 375 then perm374 else perm375))) else (if k < 380 then (if k < 378 then (if k < 377 then perm376 else perm377) else (if k < 379 then perm378 else perm379)) else (if k < 382 then (if k < 381 then perm380 else perm381) else (if k < 383 then perm382 else perm383)))))

private def asPermPart12 (k : ℕ) : Equiv.Perm (Fin 6) :=
  (if k < 400 then (if k < 392 then (if k < 388 then (if k < 386 then (if k < 385 then perm384 else perm385) else (if k < 387 then perm386 else perm387)) else (if k < 390 then (if k < 389 then perm388 else perm389) else (if k < 391 then perm390 else perm391))) else (if k < 396 then (if k < 394 then (if k < 393 then perm392 else perm393) else (if k < 395 then perm394 else perm395)) else (if k < 398 then (if k < 397 then perm396 else perm397) else (if k < 399 then perm398 else perm399)))) else (if k < 408 then (if k < 404 then (if k < 402 then (if k < 401 then perm400 else perm401) else (if k < 403 then perm402 else perm403)) else (if k < 406 then (if k < 405 then perm404 else perm405) else (if k < 407 then perm406 else perm407))) else (if k < 412 then (if k < 410 then (if k < 409 then perm408 else perm409) else (if k < 411 then perm410 else perm411)) else (if k < 414 then (if k < 413 then perm412 else perm413) else (if k < 415 then perm414 else perm415)))))

private def asPermPart13 (k : ℕ) : Equiv.Perm (Fin 6) :=
  (if k < 432 then (if k < 424 then (if k < 420 then (if k < 418 then (if k < 417 then perm416 else perm417) else (if k < 419 then perm418 else perm419)) else (if k < 422 then (if k < 421 then perm420 else perm421) else (if k < 423 then perm422 else perm423))) else (if k < 428 then (if k < 426 then (if k < 425 then perm424 else perm425) else (if k < 427 then perm426 else perm427)) else (if k < 430 then (if k < 429 then perm428 else perm429) else (if k < 431 then perm430 else perm431)))) else (if k < 440 then (if k < 436 then (if k < 434 then (if k < 433 then perm432 else perm433) else (if k < 435 then perm434 else perm435)) else (if k < 438 then (if k < 437 then perm436 else perm437) else (if k < 439 then perm438 else perm439))) else (if k < 444 then (if k < 442 then (if k < 441 then perm440 else perm441) else (if k < 443 then perm442 else perm443)) else (if k < 446 then (if k < 445 then perm444 else perm445) else (if k < 447 then perm446 else perm447)))))

private def asPermPart14 (k : ℕ) : Equiv.Perm (Fin 6) :=
  (if k < 464 then (if k < 456 then (if k < 452 then (if k < 450 then (if k < 449 then perm448 else perm449) else (if k < 451 then perm450 else perm451)) else (if k < 454 then (if k < 453 then perm452 else perm453) else (if k < 455 then perm454 else perm455))) else (if k < 460 then (if k < 458 then (if k < 457 then perm456 else perm457) else (if k < 459 then perm458 else perm459)) else (if k < 462 then (if k < 461 then perm460 else perm461) else (if k < 463 then perm462 else perm463)))) else (if k < 472 then (if k < 468 then (if k < 466 then (if k < 465 then perm464 else perm465) else (if k < 467 then perm466 else perm467)) else (if k < 470 then (if k < 469 then perm468 else perm469) else (if k < 471 then perm470 else perm471))) else (if k < 476 then (if k < 474 then (if k < 473 then perm472 else perm473) else (if k < 475 then perm474 else perm475)) else (if k < 478 then (if k < 477 then perm476 else perm477) else (if k < 479 then perm478 else perm479)))))

private def asPermPart15 (k : ℕ) : Equiv.Perm (Fin 6) :=
  (if k < 496 then (if k < 488 then (if k < 484 then (if k < 482 then (if k < 481 then perm480 else perm481) else (if k < 483 then perm482 else perm483)) else (if k < 486 then (if k < 485 then perm484 else perm485) else (if k < 487 then perm486 else perm487))) else (if k < 492 then (if k < 490 then (if k < 489 then perm488 else perm489) else (if k < 491 then perm490 else perm491)) else (if k < 494 then (if k < 493 then perm492 else perm493) else (if k < 495 then perm494 else perm495)))) else (if k < 504 then (if k < 500 then (if k < 498 then (if k < 497 then perm496 else perm497) else (if k < 499 then perm498 else perm499)) else (if k < 502 then (if k < 501 then perm500 else perm501) else (if k < 503 then perm502 else perm503))) else (if k < 508 then (if k < 506 then (if k < 505 then perm504 else perm505) else (if k < 507 then perm506 else perm507)) else (if k < 510 then (if k < 509 then perm508 else perm509) else (if k < 511 then perm510 else perm511)))))

private def asPermPart16 (k : ℕ) : Equiv.Perm (Fin 6) :=
  (if k < 528 then (if k < 520 then (if k < 516 then (if k < 514 then (if k < 513 then perm512 else perm513) else (if k < 515 then perm514 else perm515)) else (if k < 518 then (if k < 517 then perm516 else perm517) else (if k < 519 then perm518 else perm519))) else (if k < 524 then (if k < 522 then (if k < 521 then perm520 else perm521) else (if k < 523 then perm522 else perm523)) else (if k < 526 then (if k < 525 then perm524 else perm525) else (if k < 527 then perm526 else perm527)))) else (if k < 536 then (if k < 532 then (if k < 530 then (if k < 529 then perm528 else perm529) else (if k < 531 then perm530 else perm531)) else (if k < 534 then (if k < 533 then perm532 else perm533) else (if k < 535 then perm534 else perm535))) else (if k < 540 then (if k < 538 then (if k < 537 then perm536 else perm537) else (if k < 539 then perm538 else perm539)) else (if k < 542 then (if k < 541 then perm540 else perm541) else (if k < 543 then perm542 else perm543)))))

private def asPermPart17 (k : ℕ) : Equiv.Perm (Fin 6) :=
  (if k < 560 then (if k < 552 then (if k < 548 then (if k < 546 then (if k < 545 then perm544 else perm545) else (if k < 547 then perm546 else perm547)) else (if k < 550 then (if k < 549 then perm548 else perm549) else (if k < 551 then perm550 else perm551))) else (if k < 556 then (if k < 554 then (if k < 553 then perm552 else perm553) else (if k < 555 then perm554 else perm555)) else (if k < 558 then (if k < 557 then perm556 else perm557) else (if k < 559 then perm558 else perm559)))) else (if k < 568 then (if k < 564 then (if k < 562 then (if k < 561 then perm560 else perm561) else (if k < 563 then perm562 else perm563)) else (if k < 566 then (if k < 565 then perm564 else perm565) else (if k < 567 then perm566 else perm567))) else (if k < 572 then (if k < 570 then (if k < 569 then perm568 else perm569) else (if k < 571 then perm570 else perm571)) else (if k < 574 then (if k < 573 then perm572 else perm573) else (if k < 575 then perm574 else perm575)))))

private def asPermPart18 (k : ℕ) : Equiv.Perm (Fin 6) :=
  (if k < 592 then (if k < 584 then (if k < 580 then (if k < 578 then (if k < 577 then perm576 else perm577) else (if k < 579 then perm578 else perm579)) else (if k < 582 then (if k < 581 then perm580 else perm581) else (if k < 583 then perm582 else perm583))) else (if k < 588 then (if k < 586 then (if k < 585 then perm584 else perm585) else (if k < 587 then perm586 else perm587)) else (if k < 590 then (if k < 589 then perm588 else perm589) else (if k < 591 then perm590 else perm591)))) else (if k < 600 then (if k < 596 then (if k < 594 then (if k < 593 then perm592 else perm593) else (if k < 595 then perm594 else perm595)) else (if k < 598 then (if k < 597 then perm596 else perm597) else (if k < 599 then perm598 else perm599))) else (if k < 604 then (if k < 602 then (if k < 601 then perm600 else perm601) else (if k < 603 then perm602 else perm603)) else (if k < 606 then (if k < 605 then perm604 else perm605) else (if k < 607 then perm606 else perm607)))))

private def asPermPart19 (k : ℕ) : Equiv.Perm (Fin 6) :=
  (if k < 624 then (if k < 616 then (if k < 612 then (if k < 610 then (if k < 609 then perm608 else perm609) else (if k < 611 then perm610 else perm611)) else (if k < 614 then (if k < 613 then perm612 else perm613) else (if k < 615 then perm614 else perm615))) else (if k < 620 then (if k < 618 then (if k < 617 then perm616 else perm617) else (if k < 619 then perm618 else perm619)) else (if k < 622 then (if k < 621 then perm620 else perm621) else (if k < 623 then perm622 else perm623)))) else (if k < 632 then (if k < 628 then (if k < 626 then (if k < 625 then perm624 else perm625) else (if k < 627 then perm626 else perm627)) else (if k < 630 then (if k < 629 then perm628 else perm629) else (if k < 631 then perm630 else perm631))) else (if k < 636 then (if k < 634 then (if k < 633 then perm632 else perm633) else (if k < 635 then perm634 else perm635)) else (if k < 638 then (if k < 637 then perm636 else perm637) else (if k < 639 then perm638 else perm639)))))

private def asPermPart20 (k : ℕ) : Equiv.Perm (Fin 6) :=
  (if k < 656 then (if k < 648 then (if k < 644 then (if k < 642 then (if k < 641 then perm640 else perm641) else (if k < 643 then perm642 else perm643)) else (if k < 646 then (if k < 645 then perm644 else perm645) else (if k < 647 then perm646 else perm647))) else (if k < 652 then (if k < 650 then (if k < 649 then perm648 else perm649) else (if k < 651 then perm650 else perm651)) else (if k < 654 then (if k < 653 then perm652 else perm653) else (if k < 655 then perm654 else perm655)))) else (if k < 664 then (if k < 660 then (if k < 658 then (if k < 657 then perm656 else perm657) else (if k < 659 then perm658 else perm659)) else (if k < 662 then (if k < 661 then perm660 else perm661) else (if k < 663 then perm662 else perm663))) else (if k < 668 then (if k < 666 then (if k < 665 then perm664 else perm665) else (if k < 667 then perm666 else perm667)) else (if k < 670 then (if k < 669 then perm668 else perm669) else (if k < 671 then perm670 else perm671)))))

private def asPermPart21 (k : ℕ) : Equiv.Perm (Fin 6) :=
  (if k < 688 then (if k < 680 then (if k < 676 then (if k < 674 then (if k < 673 then perm672 else perm673) else (if k < 675 then perm674 else perm675)) else (if k < 678 then (if k < 677 then perm676 else perm677) else (if k < 679 then perm678 else perm679))) else (if k < 684 then (if k < 682 then (if k < 681 then perm680 else perm681) else (if k < 683 then perm682 else perm683)) else (if k < 686 then (if k < 685 then perm684 else perm685) else (if k < 687 then perm686 else perm687)))) else (if k < 696 then (if k < 692 then (if k < 690 then (if k < 689 then perm688 else perm689) else (if k < 691 then perm690 else perm691)) else (if k < 694 then (if k < 693 then perm692 else perm693) else (if k < 695 then perm694 else perm695))) else (if k < 700 then (if k < 698 then (if k < 697 then perm696 else perm697) else (if k < 699 then perm698 else perm699)) else (if k < 702 then (if k < 701 then perm700 else perm701) else (if k < 703 then perm702 else perm703)))))

private def asPermPart22 (k : ℕ) : Equiv.Perm (Fin 6) :=
  (if k < 712 then (if k < 708 then (if k < 706 then (if k < 705 then perm704 else perm705) else (if k < 707 then perm706 else perm707)) else (if k < 710 then (if k < 709 then perm708 else perm709) else (if k < 711 then perm710 else perm711))) else (if k < 716 then (if k < 714 then (if k < 713 then perm712 else perm713) else (if k < 715 then perm714 else perm715)) else (if k < 718 then (if k < 717 then perm716 else perm717) else (if k < 719 then perm718 else perm719))))

def asPerm (k : ℕ) : Equiv.Perm (Fin 6) :=
  (if k < 352 then (if k < 160 then (if k < 64 then (if k < 32 then asPermPart0 k else asPermPart1 k) else (if k < 96 then asPermPart2 k else (if k < 128 then asPermPart3 k else asPermPart4 k))) else (if k < 256 then (if k < 192 then asPermPart5 k else (if k < 224 then asPermPart6 k else asPermPart7 k)) else (if k < 288 then asPermPart8 k else (if k < 320 then asPermPart9 k else asPermPart10 k)))) else (if k < 544 then (if k < 448 then (if k < 384 then asPermPart11 k else (if k < 416 then asPermPart12 k else asPermPart13 k)) else (if k < 480 then asPermPart14 k else (if k < 512 then asPermPart15 k else asPermPart16 k))) else (if k < 640 then (if k < 576 then asPermPart17 k else (if k < 608 then asPermPart18 k else asPermPart19 k)) else (if k < 672 then asPermPart20 k else (if k < 704 then asPermPart21 k else asPermPart22 k)))))

private def degreesPart0 (k : ℕ) : ℕ :=
  (if k < 20 then (if k < 11 then (if k < 6 then (if k < 4 then (if k < 3 then 0 else 0) else (if k < 5 then 0 else 0)) else (if k < 9 then (if k < 7 then 0 else 0) else (if k < 10 then 0 else 0))) else (if k < 16 then (if k < 13 then (if k < 12 then 0 else 0) else (if k < 14 then 0 else 0)) else (if k < 18 then (if k < 17 then 120 else 120) else (if k < 19 then 0 else 0)))) else (if k < 33 then (if k < 26 then (if k < 24 then (if k < 21 then 0 else 0) else (if k < 25 then 120 else 120)) else (if k < 28 then (if k < 27 then 120 else 0) else (if k < 32 then 0 else 120))) else (if k < 41 then (if k < 35 then (if k < 34 then 120 else 120) else (if k < 40 then 120 else 120)) else (if k < 48 then (if k < 42 then 120 else 120) else (if k < 49 then 120 else 120)))))

private def degreesPart1 (k : ℕ) : ℕ :=
  (if k < 84 then (if k < 74 then (if k < 69 then (if k < 67 then (if k < 66 then 24 else 24) else (if k < 68 then 24 else 24)) else (if k < 72 then (if k < 70 then 24 else 24) else (if k < 73 then 240 else 0))) else (if k < 80 then (if k < 76 then (if k < 75 then 0 else 0) else (if k < 77 then 0 else 0)) else (if k < 82 then (if k < 81 then 240 else 120) else (if k < 83 then 0 else 0)))) else (if k < 104 then (if k < 91 then (if k < 89 then (if k < 88 then 0 else 240) else (if k < 90 then 120 else 120)) else (if k < 97 then (if k < 96 then 0 else 240) else (if k < 98 then 120 else 120))) else (if k < 130 then (if k < 128 then (if k < 105 then 240 else 120) else (if k < 129 then 144 else 144)) else (if k < 132 then (if k < 131 then 24 else 24) else (if k < 133 then 24 else 24)))))

private def degreesPart2 (k : ℕ) : ℕ :=
  (if k < 194 then (if k < 147 then (if k < 140 then (if k < 138 then (if k < 137 then 264 else 144) else (if k < 139 then 24 else 24)) else (if k < 145 then (if k < 144 then 24 else 240) else (if k < 146 then 240 else 0))) else (if k < 160 then (if k < 153 then (if k < 152 then 0 else 240) else (if k < 154 then 240 else 120)) else (if k < 192 then (if k < 161 then 240 else 240) else (if k < 193 then 144 else 144)))) else (if k < 209 then (if k < 201 then (if k < 196 then (if k < 195 then 144 else 24) else (if k < 200 then 24 else 264)) else (if k < 203 then (if k < 202 then 144 else 144) else (if k < 208 then 24 else 264))) else (if k < 256 then (if k < 216 then (if k < 210 then 264 else 144) else (if k < 217 then 240 else 240)) else (if k < 258 then (if k < 257 then 144 else 144) else (if k < 259 then 144 else 144)))))

private def degreesPart3 (k : ℕ) : ℕ :=
  (if k < 517 then (if k < 328 then (if k < 273 then (if k < 266 then (if k < 265 then 264 else 144) else (if k < 272 then 144 else 264)) else (if k < 321 then (if k < 320 then 264 else 144) else (if k < 322 then 144 else 144))) else (if k < 513 then (if k < 384 then (if k < 329 then 264 else 144) else (if k < 385 then 144 else 144)) else (if k < 515 then (if k < 514 then 30 else 30) else (if k < 516 then 30 else 30)))) else (if k < 528 then (if k < 522 then (if k < 520 then (if k < 518 then 30 else 30) else (if k < 521 then 246 else 6)) else (if k < 524 then (if k < 523 then 6 else 6) else (if k < 525 then 6 else 6))) else (if k < 532 then (if k < 530 then (if k < 529 then 246 else 126) else (if k < 531 then 6 else 6)) else (if k < 537 then (if k < 536 then 6 else 246) else (if k < 538 then 126 else 126)))))

private def degreesPart4 (k : ℕ) : ℕ :=
  (if k < 600 then (if k < 585 then (if k < 579 then (if k < 577 then (if k < 576 then 6 else 288) else (if k < 578 then 48 else 48)) else (if k < 581 then (if k < 580 then 48 else 48) else (if k < 584 then 48 else 360))) else (if k < 592 then (if k < 587 then (if k < 586 then 0 else 0) else (if k < 588 then 0 else 0)) else (if k < 594 then (if k < 593 then 360 else 120) else (if k < 595 then 0 else 0)))) else (if k < 648 then (if k < 641 then (if k < 602 then (if k < 601 then 360 else 120) else (if k < 640 then 120 else 288)) else (if k < 643 then (if k < 642 then 168 else 48) else (if k < 644 then 48 else 48))) else (if k < 656 then (if k < 650 then (if k < 649 then 384 else 144) else (if k < 651 then 24 else 24)) else (if k < 658 then (if k < 657 then 360 else 240) else (if k < 704 then 0 else 288)))))

private def degreesPart5 (k : ℕ) : ℕ :=
  (if k < 1040 then (if k < 1027 then (if k < 714 then (if k < 712 then (if k < 706 then 168 else 168) else (if k < 713 then 384 else 144)) else (if k < 1025 then (if k < 1024 then 144 else 150) else (if k < 1026 then 150 else 30))) else (if k < 1033 then (if k < 1029 then (if k < 1028 then 30 else 30) else (if k < 1032 then 30 else 270)) else (if k < 1035 then (if k < 1034 then 150 else 30) else (if k < 1036 then 30 else 30)))) else (if k < 1057 then (if k < 1048 then (if k < 1042 then (if k < 1041 then 246 else 246) else (if k < 1043 then 6 else 6)) else (if k < 1050 then (if k < 1049 then 246 else 246) else (if k < 1056 then 126 else 246))) else (if k < 1091 then (if k < 1089 then (if k < 1088 then 246 else 294) else (if k < 1090 then 174 else 54)) else (if k < 1096 then (if k < 1092 then 54 else 54) else (if k < 1097 then 390 else 150)))))

private def degreesPart6 (k : ℕ) : ℕ :=
  (if k < 1216 then (if k < 1153 then (if k < 1106 then (if k < 1104 then (if k < 1099 then 30 else 30) else (if k < 1105 then 366 else 246)) else (if k < 1113 then (if k < 1112 then 6 else 366) else (if k < 1152 then 246 else 288))) else (if k < 1161 then (if k < 1155 then (if k < 1154 then 288 else 48) else (if k < 1160 then 48 else 408)) else (if k < 1168 then (if k < 1162 then 288 else 48) else (if k < 1169 then 360 else 360)))) else (if k < 1537 then (if k < 1225 then (if k < 1218 then (if k < 1217 then 288 else 288) else (if k < 1224 then 168 else 408)) else (if k < 1281 then (if k < 1280 then 288 else 288) else (if k < 1536 then 288 else 150))) else (if k < 1544 then (if k < 1539 then (if k < 1538 then 150 else 150) else (if k < 1540 then 30 else 30)) else (if k < 1546 then (if k < 1545 then 270 else 150) else (if k < 1547 then 150 else 30)))))

private def degreesPart7 (k : ℕ) : ℕ :=
  (if k < 1666 then (if k < 1603 then (if k < 1561 then (if k < 1554 then (if k < 1553 then 270 else 270) else (if k < 1560 then 150 else 246)) else (if k < 1601 then (if k < 1600 then 246 else 294) else (if k < 1602 then 174 else 174))) else (if k < 1616 then (if k < 1609 then (if k < 1608 then 54 else 390) else (if k < 1610 then 150 else 150)) else (if k < 1664 then (if k < 1617 then 390 else 270) else (if k < 1665 then 294 else 294)))) else (if k < 2051 then (if k < 1729 then (if k < 1673 then (if k < 1672 then 174 else 414) else (if k < 1728 then 294 else 288)) else (if k < 2049 then (if k < 2048 then 288 else 150) else (if k < 2050 then 150 else 150))) else (if k < 2064 then (if k < 2057 then (if k < 2056 then 150 else 270) else (if k < 2058 then 150 else 150)) else (if k < 2112 then (if k < 2065 then 270 else 270) else (if k < 2113 then 294 else 174)))))

private def degreesPart8 (k : ℕ) : ℕ :=
  (if k < 4099 then (if k < 2568 then (if k < 2177 then (if k < 2121 then (if k < 2120 then 174 else 390) else (if k < 2176 then 150 else 294)) else (if k < 2561 then (if k < 2560 then 294 else 150) else (if k < 2562 then 150 else 150))) else (if k < 3072 then (if k < 2624 then (if k < 2569 then 270 else 150) else (if k < 2625 then 294 else 174)) else (if k < 4097 then (if k < 3073 then 150 else 150) else (if k < 4098 then 32 else 32)))) else (if k < 4108 then (if k < 4104 then (if k < 4101 then (if k < 4100 then 32 else 32) else (if k < 4102 then 32 else 32)) else (if k < 4106 then (if k < 4105 then 248 else 8) else (if k < 4107 then 8 else 8))) else (if k < 4114 then (if k < 4112 then (if k < 4109 then 8 else 8) else (if k < 4113 then 248 else 128)) else (if k < 4116 then (if k < 4115 then 8 else 8) else (if k < 4120 then 8 else 248)))))

private def degreesPart9 (k : ℕ) : ℕ :=
  (if k < 4178 then (if k < 4165 then (if k < 4161 then (if k < 4123 then (if k < 4122 then 128 else 128) else (if k < 4160 then 8 else 290)) else (if k < 4163 then (if k < 4162 then 50 else 50) else (if k < 4164 then 50 else 50))) else (if k < 4171 then (if k < 4169 then (if k < 4168 then 50 else 362) else (if k < 4170 then 2 else 2)) else (if k < 4176 then (if k < 4172 then 2 else 2) else (if k < 4177 then 362 else 122)))) else (if k < 4232 then (if k < 4186 then (if k < 4184 then (if k < 4179 then 2 else 2) else (if k < 4185 then 362 else 122)) else (if k < 4225 then (if k < 4224 then 122 else 290) else (if k < 4226 then 170 else 50))) else (if k < 4240 then (if k < 4234 then (if k < 4233 then 386 else 146) else (if k < 4235 then 26 else 26)) else (if k < 4242 then (if k < 4241 then 362 else 242) else (if k < 4288 then 2 else 290)))))

private def degreesPart10 (k : ℕ) : ℕ :=
  (if k < 4626 then (if k < 4613 then (if k < 4609 then (if k < 4297 then (if k < 4296 then 170 else 386) else (if k < 4608 then 146 else 300)) else (if k < 4611 then (if k < 4610 then 60 else 60) else (if k < 4612 then 60 else 60))) else (if k < 4619 then (if k < 4617 then (if k < 4616 then 60 else 372) else (if k < 4618 then 12 else 12)) else (if k < 4624 then (if k < 4620 then 12 else 12) else (if k < 4625 then 372 else 132)))) else (if k < 4675 then (if k < 4634 then (if k < 4632 then (if k < 4627 then 12 else 12) else (if k < 4633 then 372 else 132)) else (if k < 4673 then (if k < 4672 then 132 else 432) else (if k < 4674 then 72 else 72))) else (if k < 4682 then (if k < 4680 then (if k < 4676 then 72 else 72) else (if k < 4681 then 480 else 0)) else (if k < 4688 then (if k < 4683 then 0 else 0) else (if k < 4689 then 480 else 120)))))

private def degreesPart11 (k : ℕ) : ℕ :=
  (if k < 5120 then (if k < 4745 then (if k < 4737 then (if k < 4697 then (if k < 4696 then 0 else 480) else (if k < 4736 then 120 else 432)) else (if k < 4739 then (if k < 4738 then 192 else 72) else (if k < 4744 then 72 else 504))) else (if k < 4800 then (if k < 4752 then (if k < 4746 then 144 else 24) else (if k < 4753 then 480 else 240)) else (if k < 4808 then (if k < 4801 then 432 else 192) else (if k < 4809 then 504 else 144)))) else (if k < 5137 then (if k < 5129 then (if k < 5122 then (if k < 5121 then 300 else 180) else (if k < 5128 then 60 else 396)) else (if k < 5131 then (if k < 5130 then 156 else 36) else (if k < 5136 then 36 else 372))) else (if k < 5186 then (if k < 5184 then (if k < 5138 then 252 else 12) else (if k < 5185 then 438 else 198)) else (if k < 5192 then (if k < 5187 then 78 else 78) else (if k < 5193 then 510 else 150)))))

private def degreesPart12 (k : ℕ) : ℕ :=
  (if k < 8193 then (if k < 5633 then (if k < 5249 then (if k < 5201 then (if k < 5200 then 30 else 486) else (if k < 5248 then 246 else 432)) else (if k < 5257 then (if k < 5256 then 312 else 528) else (if k < 5632 then 288 else 300))) else (if k < 5697 then (if k < 5641 then (if k < 5640 then 180 else 396) else (if k < 5696 then 156 else 438)) else (if k < 5705 then (if k < 5704 then 198 else 510) else (if k < 8192 then 150 else 152)))) else (if k < 8203 then (if k < 8197 then (if k < 8195 then (if k < 8194 then 152 else 32) else (if k < 8196 then 32 else 32)) else (if k < 8201 then (if k < 8200 then 32 else 272) else (if k < 8202 then 152 else 32))) else (if k < 8210 then (if k < 8208 then (if k < 8204 then 32 else 32) else (if k < 8209 then 248 else 248)) else (if k < 8216 then (if k < 8211 then 8 else 8) else (if k < 8217 then 248 else 248)))))

private def degreesPart13 (k : ℕ) : ℕ :=
  (if k < 8281 then (if k < 8264 then (if k < 8257 then (if k < 8225 then (if k < 8224 then 128 else 248) else (if k < 8256 then 248 else 296)) else (if k < 8259 then (if k < 8258 then 176 else 56) else (if k < 8260 then 56 else 56))) else (if k < 8272 then (if k < 8266 then (if k < 8265 then 392 else 152) else (if k < 8267 then 32 else 32)) else (if k < 8274 then (if k < 8273 then 368 else 248) else (if k < 8280 then 8 else 368)))) else (if k < 8336 then (if k < 8323 then (if k < 8321 then (if k < 8320 then 248 else 290) else (if k < 8322 then 290 else 50)) else (if k < 8329 then (if k < 8328 then 50 else 410) else (if k < 8330 then 290 else 50))) else (if k < 8386 then (if k < 8384 then (if k < 8337 then 362 else 362) else (if k < 8385 then 290 else 290)) else (if k < 8393 then (if k < 8392 then 170 else 410) else (if k < 8448 then 290 else 290)))))

private def degreesPart14 (k : ℕ) : ℕ :=
  (if k < 8777 then (if k < 8720 then (if k < 8712 then (if k < 8705 then (if k < 8704 then 290 else 302) else (if k < 8706 then 182 else 62)) else (if k < 8714 then (if k < 8713 then 398 else 158) else (if k < 8715 then 38 else 38))) else (if k < 8769 then (if k < 8722 then (if k < 8721 then 374 else 254) else (if k < 8768 then 14 else 440)) else (if k < 8771 then (if k < 8770 then 200 else 80) else (if k < 8776 then 80 else 512)))) else (if k < 9216 then (if k < 8832 then (if k < 8784 then (if k < 8778 then 152 else 32) else (if k < 8785 then 488 else 248)) else (if k < 8840 then (if k < 8833 then 434 else 314) else (if k < 8841 then 530 else 290))) else (if k < 9224 then (if k < 9218 then (if k < 9217 then 300 else 300) else (if k < 9219 then 60 else 60)) else (if k < 9226 then (if k < 9225 then 420 else 300) else (if k < 9232 then 60 else 372)))))

private def degreesPart15 (k : ℕ) : ℕ :=
  (if k < 12289 then (if k < 9728 then (if k < 9288 then (if k < 9281 then (if k < 9280 then 372 else 444) else (if k < 9282 then 324 else 84)) else (if k < 9344 then (if k < 9289 then 540 else 300) else (if k < 9345 then 432 else 432))) else (if k < 9737 then (if k < 9730 then (if k < 9729 then 300 else 300) else (if k < 9736 then 180 else 420)) else (if k < 9793 then (if k < 9792 then 300 else 444) else (if k < 12288 then 324 else 152)))) else (if k < 12304 then (if k < 12296 then (if k < 12291 then (if k < 12290 then 152 else 152) else (if k < 12292 then 32 else 32)) else (if k < 12298 then (if k < 12297 then 272 else 152) else (if k < 12299 then 152 else 32))) else (if k < 12313 then (if k < 12306 then (if k < 12305 then 272 else 272) else (if k < 12312 then 152 else 248)) else (if k < 12353 then (if k < 12352 then 248 else 296) else (if k < 12354 then 176 else 176)))))

private def degreesPart16 (k : ℕ) : ℕ :=
  (if k < 12809 then (if k < 12418 then (if k < 12368 then (if k < 12361 then (if k < 12360 then 56 else 392) else (if k < 12362 then 152 else 152)) else (if k < 12416 then (if k < 12369 then 392 else 272) else (if k < 12417 then 296 else 296))) else (if k < 12481 then (if k < 12425 then (if k < 12424 then 176 else 416) else (if k < 12480 then 296 else 290)) else (if k < 12801 then (if k < 12800 then 290 else 302) else (if k < 12808 then 182 else 398)))) else (if k < 13320 then (if k < 12873 then (if k < 12865 then (if k < 12864 then 158 else 440) else (if k < 12872 then 200 else 512)) else (if k < 13313 then (if k < 13312 then 152 else 302) else (if k < 13314 then 302 else 182))) else (if k < 13824 then (if k < 13376 then (if k < 13321 then 422 else 302) else (if k < 13377 then 446 else 326)) else (if k < 16384 then (if k < 13825 then 300 else 300) else (if k < 16385 then 152 else 152)))))

private def degreesPart17 (k : ℕ) : ℕ :=
  (if k < 20482 then (if k < 16449 then (if k < 16394 then (if k < 16392 then (if k < 16387 then 152 else 152) else (if k < 16393 then 272 else 152)) else (if k < 16401 then (if k < 16400 then 152 else 272) else (if k < 16448 then 272 else 296))) else (if k < 16512 then (if k < 16456 then (if k < 16450 then 176 else 176) else (if k < 16457 then 392 else 152)) else (if k < 20480 then (if k < 16513 then 296 else 296) else (if k < 20481 then 152 else 152)))) else (if k < 32771 then (if k < 20545 then (if k < 20489 then (if k < 20488 then 152 else 272) else (if k < 20544 then 152 else 296)) else (if k < 24577 then (if k < 24576 then 176 else 152) else (if k < 32770 then 152 else 33))) else (if k < 32776 then (if k < 32773 then (if k < 32772 then 33 else 33) else (if k < 32774 then 33 else 33)) else (if k < 32780 then (if k < 32779 then 249 else 9) else (if k < 32781 then 9 else 9)))))

private def degreesPart18 (k : ℕ) : ℕ :=
  (if k < 33291 then (if k < 32840 then (if k < 32834 then (if k < 32788 then (if k < 32787 then 9 else 9) else (if k < 32795 then 9 else 9)) else (if k < 32836 then (if k < 32835 then 51 else 51) else (if k < 32837 then 51 else 51))) else (if k < 32850 then (if k < 32843 then (if k < 32842 then 363 else 3) else (if k < 32844 then 3 else 3)) else (if k < 32914 then (if k < 32851 then 3 else 3) else (if k < 33290 then 3 else 13)))) else (if k < 33354 then (if k < 33346 then (if k < 33298 then (if k < 33292 then 13 else 13) else (if k < 33299 then 13 else 13)) else (if k < 33348 then (if k < 33347 then 73 else 73) else (if k < 33352 then 73 else 481))) else (if k < 33866 then (if k < 33362 then (if k < 33355 then 1 else 1) else (if k < 33418 then 1 else 25)) else (if k < 36939 then (if k < 36938 then 31 else 4) else (if k < 36946 then 4 else 4)))))

private def degreesPart19 (k : ℕ) : ℕ :=
  (if k < 37897 then (if k < 37448 then (if k < 37393 then (if k < 37386 then (if k < 37385 then 28 else 18) else (if k < 37387 then 18 else 18)) else (if k < 37442 then (if k < 37394 then 138 else 18) else (if k < 37443 then 96 else 96))) else (if k < 37457 then (if k < 37450 then (if k < 37449 then 600 else 0) else (if k < 37456 then 0 else 600)) else (if k < 37512 then (if k < 37506 then 120 else 96) else (if k < 37513 then 624 else 144)))) else (if k < 41538 then (if k < 37961 then (if k < 37954 then (if k < 37898 then 162 else 42) else (if k < 37960 then 102 else 630)) else (if k < 41481 then (if k < 41034 then 150 else 34) else (if k < 41482 then 164 else 44))) else (if k < 65538 then (if k < 41545 then (if k < 41544 then 104 else 632) else (if k < 65537 then 152 else 153)) else (if k < 65540 then (if k < 65539 then 33 else 33) else (if k < 65541 then 33 else 33)))))

private def degreesPart20 (k : ℕ) : ℕ :=
  (if k < 65602 then (if k < 65555 then (if k < 65548 then (if k < 65546 then (if k < 65545 then 273 else 153) else (if k < 65547 then 33 else 33)) else (if k < 65553 then (if k < 65552 then 33 else 249) else (if k < 65554 then 249 else 9))) else (if k < 65568 then (if k < 65561 then (if k < 65560 then 9 else 249) else (if k < 65562 then 249 else 129)) else (if k < 65600 then (if k < 65569 then 249 else 249) else (if k < 65601 then 297 else 177)))) else (if k < 65617 then (if k < 65609 then (if k < 65604 then (if k < 65603 then 57 else 57) else (if k < 65608 then 57 else 393)) else (if k < 65611 then (if k < 65610 then 153 else 33) else (if k < 65616 then 33 else 369))) else (if k < 65664 then (if k < 65624 then (if k < 65618 then 249 else 9) else (if k < 65625 then 369 else 249)) else (if k < 65666 then (if k < 65665 then 291 else 291) else (if k < 65667 then 51 else 51)))))

private def degreesPart21 (k : ℕ) : ℕ :=
  (if k < 66563 then (if k < 65736 then (if k < 65681 then (if k < 65674 then (if k < 65673 then 411 else 291) else (if k < 65680 then 51 else 363)) else (if k < 65729 then (if k < 65728 then 363 else 291) else (if k < 65730 then 291 else 171))) else (if k < 66122 then (if k < 65792 then (if k < 65737 then 411 else 291) else (if k < 65793 then 291 else 291)) else (if k < 66561 then (if k < 66560 then 33 else 301) else (if k < 66562 then 301 else 61)))) else (if k < 66626 then (if k < 66576 then (if k < 66569 then (if k < 66568 then 61 else 421) else (if k < 66570 then 301 else 61)) else (if k < 66624 then (if k < 66577 then 373 else 373) else (if k < 66625 then 445 else 325))) else (if k < 66689 then (if k < 66633 then (if k < 66632 then 85 else 541) else (if k < 66688 then 301 else 433)) else (if k < 67073 then (if k < 67072 then 433 else 301) else (if k < 67074 then 301 else 181)))))

private def degreesPart22 (k : ℕ) : ℕ :=
  (if k < 73738 then (if k < 70216 then (if k < 69706 then (if k < 67136 then (if k < 67081 then 421 else 301) else (if k < 67137 then 445 else 325)) else (if k < 70154 then (if k < 70153 then 35 else 165) else (if k < 70210 then 45 else 105))) else (if k < 73730 then (if k < 73728 then (if k < 70217 then 633 else 153) else (if k < 73729 then 304 else 304)) else (if k < 73736 then (if k < 73731 then 64 else 64) else (if k < 73737 then 424 else 304)))) else (if k < 73856 then (if k < 73793 then (if k < 73745 then (if k < 73744 then 64 else 376) else (if k < 73792 then 376 else 448)) else (if k < 73800 then (if k < 73794 then 328 else 88) else (if k < 73801 then 544 else 304))) else (if k < 77826 then (if k < 77824 then (if k < 73857 then 436 else 436) else (if k < 77825 then 304 else 304)) else (if k < 77833 then (if k < 77832 then 184 else 424) else (if k < 77888 then 304 else 448)))))

private def degreesPart23 (k : ℕ) : ℕ :=
  (if k < 98370 then (if k < 98315 then (if k < 98308 then (if k < 98306 then (if k < 98305 then 328 else 153) else (if k < 98307 then 153 else 33)) else (if k < 98313 then (if k < 98312 then 33 else 273) else (if k < 98314 then 153 else 153))) else (if k < 98328 then (if k < 98321 then (if k < 98320 then 33 else 273) else (if k < 98322 then 273 else 153)) else (if k < 98368 then (if k < 98329 then 249 else 249) else (if k < 98369 then 297 else 177)))) else (if k < 98433 then (if k < 98378 then (if k < 98376 then (if k < 98371 then 177 else 57) else (if k < 98377 then 393 else 153)) else (if k < 98385 then (if k < 98384 then 153 else 393) else (if k < 98432 then 273 else 297))) else (if k < 98496 then (if k < 98440 then (if k < 98434 then 297 else 177) else (if k < 98441 then 417 else 297)) else (if k < 99328 then (if k < 98497 then 291 else 291) else (if k < 99329 then 303 else 303)))))

private def degreesPart24 (k : ℕ) : ℕ :=
  (if k < 131072 then (if k < 106497 then (if k < 99393 then (if k < 99337 then (if k < 99336 then 183 else 423) else (if k < 99392 then 303 else 447)) else (if k < 99841 then (if k < 99840 then 327 else 301) else (if k < 106496 then 301 else 305))) else (if k < 106560 then (if k < 106504 then (if k < 106498 then 305 else 185) else (if k < 106505 then 425 else 305)) else (if k < 110592 then (if k < 106561 then 449 else 329) else (if k < 110593 then 304 else 304)))) else (if k < 131089 then (if k < 131080 then (if k < 131074 then (if k < 131073 then 153 else 153) else (if k < 131075 then 153 else 153)) else (if k < 131082 then (if k < 131081 then 273 else 153) else (if k < 131088 then 153 else 273))) else (if k < 131144 then (if k < 131137 then (if k < 131136 then 273 else 297) else (if k < 131138 then 177 else 177)) else (if k < 131200 then (if k < 131145 then 393 else 153) else (if k < 131201 then 297 else 297)))))

private def degreesPart25 (k : ℕ) : ℕ :=
  (if k < 163849 then (if k < 163842 then (if k < 163841 then 153 else 153) else (if k < 163848 then 153 else 273)) else (if k < 163905 then (if k < 163904 then 153 else 297) else (if k < 196608 then 177 else (if k < 196609 then 153 else 153))))

def degrees (k : ℕ) : ℕ :=
  (if k < 8218 then (if k < 1098 then (if k < 264 then (if k < 65 then degreesPart0 k else (if k < 136 then degreesPart1 k else degreesPart2 k)) else (if k < 539 then degreesPart3 k else (if k < 705 then degreesPart4 k else degreesPart5 k))) else (if k < 4121 then (if k < 1552 then degreesPart6 k else (if k < 2114 then degreesPart7 k else degreesPart8 k)) else (if k < 4690 then (if k < 4289 then degreesPart9 k else degreesPart10 k) else (if k < 5194 then degreesPart11 k else degreesPart12 k)))) else (if k < 37002 then (if k < 12355 then (if k < 8449 then degreesPart13 k else (if k < 9233 then degreesPart14 k else degreesPart15 k)) else (if k < 16386 then degreesPart16 k else (if k < 32786 then degreesPart17 k else degreesPart18 k))) else (if k < 67080 then (if k < 65544 then degreesPart19 k else (if k < 65672 then degreesPart20 k else degreesPart21 k)) else (if k < 99330 then (if k < 77889 then degreesPart22 k else degreesPart23 k) else (if k < 163840 then degreesPart24 k else degreesPart25 k)))))

private def address (e : Edges) : ℕ := (e.map fun a => 8 ^ (6 * (a / 10) + a % 10)).sum

def route (e : Edges) : Link 6 :=
  let r := asPerm (degrees ((e.map fun a => 8 ^ (a / 10)).sum))
  let c := asPerm (degrees ((e.map fun a => 8 ^ (a % 10)).sum))
  let v := routeCode (address (e.map (turn r c)))
  let t := decide ((v / 1024) % 2 = 1)
  ⟨v % 1024, t, (if t then c else r).trans (asPerm ((v / 2048) % 1024)),
    (if t then r else c).trans (asPerm (v / 2097152))⟩

end LihWang.WX02.SmallReplay.Six
end
