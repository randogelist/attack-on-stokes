import LihWang.WX02.Spine.SmallReduction

/-! Order five. Every lookup is checked against the supplied word. -/
noncomputable section
namespace LihWang.WX02.SmallReplay.Five

set_option maxHeartbeats 60000000
set_option maxRecDepth 65536

private def routeCodePart0 (k : ℕ) : ℕ :=
  (if k < 32777 then (if k < 75 then (if k < 12 then (if k < 6 then (if k < 4 then (if k < 3 then 0 else 1) else (if k < 5 then 2 else 3)) else (if k < 10 then (if k < 9 then 4 else 60) else (if k < 11 then 62 else 66))) else (if k < 20 then (if k < 18 then (if k < 13 then 76 else 134) else (if k < 19 then 5 else 6)) else (if k < 73 then (if k < 27 then 7 else 11) else (if k < 74 then 63 else 67)))) else (if k < 594 then (if k < 146 then (if k < 82 then (if k < 76 then 77 else 135) else (if k < 83 then 78 else 132)) else (if k < 586 then (if k < 585 then 18 else 68) else (if k < 587 then 79 else 136))) else (if k < 32771 then (if k < 32769 then (if k < 4681 then 168 else 80) else (if k < 32770 then 316 else 318)) else (if k < 32773 then (if k < 32772 then 322 else 332) else (if k < 32776 then 390 else 12349))))) else (if k < 33353 then (if k < 32840 then (if k < 32785 then (if k < 32779 then (if k < 32778 then 94 else 96) else (if k < 32780 then 102 else 236)) else (if k < 32787 then (if k < 32786 then 70 else 104) else (if k < 32794 then 148 else 145))) else (if k < 32849 then (if k < 32842 then (if k < 32841 then 64 else 97) else (if k < 32843 then 103 else 237)) else (if k < 32913 then (if k < 32850 then 107 else 163) else (if k < 33352 then 166 else 69)))) else (if k < 65546 then (if k < 65538 then (if k < 33361 then (if k < 33354 then 118 else 222) else (if k < 37448 then 169 else 81)) else (if k < 65540 then (if k < 65539 then 1573125 else 262) else (if k < 65545 then 263 else 326))) else (if k < 65554 then (if k < 65552 then (if k < 65547 then 360 else 404) else (if k < 65553 then 12296 else 1572879)) else (if k < 65608 then (if k < 65561 then 19 else 1572880) else (if k < 65609 then 12360 else 112))))))

private def routeCodePart1 (k : ℕ) : ℕ :=
  (if k < 262730 then (if k < 262148 then (if k < 98314 then (if k < 66120 then (if k < 65617 then (if k < 65616 then 149 else 110) else (if k < 65680 then 164 else 3145749)) else (if k < 66128 then (if k < 66121 then 119 else 195) else (if k < 98307 then 171 else 1573131))) else (if k < 98888 then (if k < 98377 then (if k < 98321 then 401 else 1573136) else (if k < 98384 then 12448 else 12426)) else (if k < 262146 then (if k < 262145 then 12481 else 61) else (if k < 262147 then 95 else 234)))) else (if k < 262211 then (if k < 262156 then (if k < 262154 then (if k < 262149 then 235 else 242) else (if k < 262155 then 1572934 else 82)) else (if k < 262209 then (if k < 262163 then 142 else 1573009) else (if k < 262210 then 1572928 else 98))) else (if k < 262282 then (if k < 262218 then (if k < 262212 then 105 else 141) else (if k < 262219 then 1572971 else 240)) else (if k < 262722 then (if k < 262721 then 1573030 else 1572933) else (if k < 262723 then 109 else 137))))) else (if k < 295489 then (if k < 294930 then (if k < 294916 then (if k < 294914 then (if k < 266817 then 1573033 else 1572945) else (if k < 294915 then 1573190 else 338)) else (if k < 294922 then (if k < 294921 then 398 else 12300) else (if k < 294923 then 13 else 14))) else (if k < 294985 then (if k < 294978 then (if k < 294977 then 20 else 393287) else (if k < 294979 then 83 else 143)) else (if k < 295049 then (if k < 294986 then 84 else 151) else (if k < 295488 then 1966102 else 798793)))) else (if k < 327753 then (if k < 327683 then (if k < 295497 then (if k < 295490 then 86 else 153) else (if k < 299584 then 205 else 89)) else (if k < 327697 then (if k < 327690 then 1573265 else 1573140) else (if k < 327746 then 1572887 else 393362))) else (if k < 524290 then (if k < 328257 then (if k < 327816 then 12444 else 12312) else (if k < 328264 then 798881 else 1585335)) else (if k < 524292 then (if k < 524291 then 1585160 else 9) else (if k < 524299 then 10 else 16))))))

private def routeCodePart2 (k : ℕ) : ℕ :=
  (if k < 2162705 then (if k < 2097234 then (if k < 557633 then (if k < 557059 then (if k < 524418 then (if k < 524355 then 1572974 else 170) else (if k < 524866 then 393237 else 1573035)) else (if k < 557122 then (if k < 557066 then 272 else 23) else (if k < 557185 then 139 else 1966104))) else (if k < 2097163 then (if k < 2097161 then (if k < 786435 then 12471 else 1585169) else (if k < 2097162 then 1966144 else 393314)) else (if k < 2097170 then (if k < 2097164 then 393321 else 393357) else (if k < 2097171 then 108 else 133)))) else (if k < 2129937 then (if k < 2097682 then (if k < 2097674 then (if k < 2097673 then 3539110 else 3932229) else (if k < 2097675 then 393325 else 393353)) else (if k < 2129930 then (if k < 2129929 then 178 else 71) else (if k < 2129931 then 393299 else 393359))) else (if k < 2130441 then (if k < 2130001 then (if k < 2129938 then 85 else 152) else (if k < 2130440 then 1572886 else 4063305)) else (if k < 2130449 then (if k < 2130442 then 393302 else 393369) else (if k < 2162698 then 175 else 146))))) else (if k < 2392578 then (if k < 2359370 then (if k < 2359299 then (if k < 2163216 then (if k < 2163209 then 12427 else 143521) else (if k < 2359298 then 143500 else 72)) else (if k < 2359306 then (if k < 2359300 then 87 else 158) else (if k < 2359307 then 1572949 else 155))) else (if k < 2359818 then (if k < 2359810 then (if k < 2359809 then 22 else 5636169) else (if k < 2359811 then 88 else 159)) else (if k < 2392074 then (if k < 2392067 then 1573039 else 160) else (if k < 2392137 then 156 else 12315)))) else (if k < 16777289 then (if k < 2621954 then (if k < 2621443 then (if k < 2392585 then 161 else 131274) else (if k < 2621506 then 138 else 3158040)) else (if k < 4227089 then (if k < 4194322 then 1716364 else 1572885) else (if k < 4456458 then 1572888 else 24))) else (if k < 16810056 then (if k < 16777291 then (if k < 16777290 then 4063301 else 917613) else (if k < 16777298 then 524425 else 131250)) else (if k < 16810058 then (if k < 16810057 then 3932233 else 524374) else (if k < 16810065 then 917657 else 131247))))))

private def routeCodePart3 (k : ℕ) : ℕ :=
  (if k < 1073774665 then (if k < 19136515 then (if k < 17301570 then (if k < 17039427 then (if k < 17039425 then (if k < 16842832 then 12449 else 1704076) else (if k < 17039426 then 5505097 else 524376)) else (if k < 17072194 then (if k < 17039434 then 131231 else 1704111) else (if k < 17072201 then 131233 else 1573066))) else (if k < 18874386 then (if k < 18874378 then (if k < 18874377 then 1585292 else 4849737) else (if k < 18874379 then 786520 else 786591)) else (if k < 18907146 then (if k < 18878473 then 182 else 3932249) else (if k < 18907153 then 917665 else 183)))) else (if k < 1073774601 then (if k < 1073774594 then (if k < 134480449 then (if k < 19136522 then 193 else 1704119) else (if k < 1073774593 then 3342425 else 319)) else (if k < 1073774596 then (if k < 1073774595 then 323 else 333) else (if k < 1073774600 then 391 else 320))) else (if k < 1073774609 then (if k < 1073774603 then (if k < 1073774602 then 393569 else 393575) else (if k < 1073774608 then 393709 else 12616)) else (if k < 1073774617 then (if k < 1073774610 then 368 else 405) else (if k < 1073774664 then 405920 else 100))))) else (if k < 1073807433 then (if k < 1073807362 then (if k < 1073774736 then (if k < 1073774672 then (if k < 1073774666 then 117 else 239) else (if k < 1073774673 then 111 else 165)) else (if k < 1073775177 then (if k < 1073775176 then 167 else 120) else (if k < 1073775184 then 223 else 172))) else (if k < 1073807376 then (if k < 1073807369 then (if k < 1073807363 then 334 else 388) else (if k < 1073807370 then 363 else 419)) else (if k < 1073807384 then (if k < 1073807377 then 366 else 420) else (if k < 1073807432 then 12682 else 367)))) else (if k < 1074003978 then (if k < 1074003970 then (if k < 1073807944 then (if k < 1073807440 then 421 else 173) else (if k < 1074003969 then 224 else 3146048)) else (if k < 1074003972 then (if k < 1074003971 then 354 else 361) else (if k < 1074003977 then 397 else 393543))) else (if k < 1074004033 then (if k < 1074003986 then (if k < 1074003979 then 339 else 399) else (if k < 1074004032 then 393618 else 1597505)) else (if k < 1074004035 then (if k < 1074004034 then 3171 else 3178) else (if k < 1074004041 then 3216 else 12665))))))

private def routeCodePart4 (k : ℕ) : ℕ :=
  (if k < 1075838994 then (if k < 1074036872 then (if k < 1074036739 then (if k < 1074004546 then (if k < 1074004544 then (if k < 1074004105 then 403 else 3270) else (if k < 1074004545 then 3146 else 3194)) else (if k < 1074008640 then (if k < 1074004553 then 3226 else 3289) else (if k < 1074036738 then 3162 else 1573227))) else (if k < 1074036801 then (if k < 1074036746 then (if k < 1074036745 then 496 else 340) else (if k < 1074036753 then 407 else 12700)) else (if k < 1074036808 then (if k < 1074036802 then 393337 else 147) else (if k < 1074036809 then 12403 else 200)))) else (if k < 1074266178 then (if k < 1074266114 then (if k < 1074037313 then (if k < 1074037312 then 174 else 798836) else (if k < 1074037320 then 207 else 206)) else (if k < 1074266122 then (if k < 1074266115 then 1573230 else 426) else (if k < 1074266177 then 395 else 123))) else (if k < 1075838985 then (if k < 1074266689 then (if k < 1074266241 then 233 else 180) else (if k < 1075838984 then 228 else 15425)) else (if k < 1075838987 then (if k < 1075838986 then 396387 else 396394) else (if k < 1075838993 then 396432 else 12657))))) else (if k < 1076101129 then (if k < 1075871760 then (if k < 1075839498 then (if k < 1075839496 then (if k < 1075839057 then 406 else 396486) else (if k < 1075839497 then 789578 else 396410)) else (if k < 1075871753 then (if k < 1075839505 then 396442 else 3251) else (if k < 1075871754 then 121 else 393363))) else (if k < 1075872265 then (if k < 1075871824 then (if k < 1075871761 then 12411 else 181) else (if k < 1075872264 then 393390 else 143476)) else (if k < 1076101122 then (if k < 1075872272 then 393423 else 176) else (if k < 1076101123 then 1576303 else 238)))) else (if k < 1090519113 then (if k < 1076101634 then (if k < 1076101193 then (if k < 1076101130 then 115 else 157) else (if k < 1076101633 then 201 else 393332)) else (if k < 1077936145 then (if k < 1076101641 then 162 else 203) else (if k < 1090519112 then 393396 else 920650))) else (if k < 1090551881 then (if k < 1090519121 then (if k < 1090519114 then 527482 else 920730) else (if k < 1090551880 then 134323 else 405620)) else (if k < 1090781249 then (if k < 1090551888 then 524495 else 131248) else (if k < 1090781250 then 524404 else 131234))))))

private def routeCodePart5 (k : ℕ) : ℕ :=
  (if k < 8589967369 then (if k < 2148008512 then (if k < 2147549256 then (if k < 1092620296 then (if k < 1092616202 then (if k < 1092616201 then 131275 else 917620) else (if k < 1092616209 then 917666 else 184)) else (if k < 2147549193 then (if k < 2147549186 then 91 else 1966354) else (if k < 2147549200 then 422 else 3539221))) else (if k < 2147778632 then (if k < 2147778569 then (if k < 2147778562 then 423 else 1573286) else (if k < 2147778625 then 3539222 else 1573318)) else (if k < 2148007945 then (if k < 2148007938 then 430 else 393493) else (if k < 2148008001 then 1585432 else 436)))) else (if k < 2164523073 then (if k < 2149842946 then (if k < 2149613584 then (if k < 2149613577 then 1728739 else 1576390) else (if k < 2149614088 then 1573300 else 158912)) else (if k < 2149843457 then (if k < 2149842953 then 1573287 else 1573294) else (if k < 2164293704 then 15552 else 27840))) else (if k < 8589967361 then (if k < 2166358025 then (if k < 2164523080 then 146624 else 1573076) else (if k < 2166358032 then 801984 else 15587)) else (if k < 8589967363 then (if k < 8589967362 then 3539264 else 393570) else (if k < 8589967364 then 393577 else 393613))))) else (if k < 8590000130 then (if k < 8589967433 then (if k < 8589967424 then (if k < 8589967371 then (if k < 8589967370 then 327 else 393555) else (if k < 8589967378 then 393615 else 402)) else (if k < 8589967426 then (if k < 8589967425 then 24641 else 99) else (if k < 8589967427 then 106 else 144))) else (if k < 8589967937 then (if k < 8589967497 then (if k < 8589967434 then 377 else 393619) else (if k < 8589967936 then 198 else 74)) else (if k < 8589967945 then (if k < 8589967938 then 122 else 154) else (if k < 8589972032 then 217 else 90)))) else (if k < 8590000201 then (if k < 8590000145 then (if k < 8590000137 then (if k < 8590000131 then 364 else 389) else (if k < 8590000138 then 341 else 408)) else (if k < 8590000194 then (if k < 8590000193 then 12683 else 12401) else (if k < 8590000200 then 150 else 1572987))) else (if k < 8590000712 then (if k < 8590000704 then (if k < 8590000264 then 437 else 1573044) else (if k < 8590000705 then 12413 else 196)) else (if k < 8590196739 then (if k < 8590196738 then 1573092 else 328) else (if k < 8590196740 then 343 else 414))))))

private def routeCodePart6 (k : ℕ) : ℕ :=
  (if k < 8592069120 then (if k < 8592031748 then (if k < 8590229569 then (if k < 8590197314 then (if k < 8590196803 then (if k < 8590196802 then 416 else 1576047) else (if k < 8590196866 then 393710 else 1573031)) else (if k < 8590229507 then (if k < 8590229506 then 1573036 else 1573205) else (if k < 8590229514 then 411 else 412))) else (if k < 8590458883 then (if k < 8590229633 then (if k < 8590229570 then 1585267 else 413) else (if k < 8590230081 then 1573038 else 1704142)) else (if k < 8592031746 then (if k < 8592031745 then 394 else 3173441) else (if k < 8592031747 then 3173 else 3203)))) else (if k < 8592064514 then (if k < 8592032257 then (if k < 8592031755 then (if k < 8592031754 then 3315 else 369) else (if k < 8592031818 then 433 else 3148998)) else (if k < 8592032259 then (if k < 8592032258 then 4721738 else 3186) else (if k < 8592032266 then 3258 else 1576115))) else (if k < 8592064585 then (if k < 8592064521 then (if k < 8592064515 then 113 else 177) else (if k < 8592064522 then 1572979 else 199)) else (if k < 8592065026 then (if k < 8592065025 then 1573065 else 131198) else (if k < 8592065033 then 188 else 1573067))))) else (if k < 8608808970 then (if k < 8606711875 then (if k < 8592294402 then (if k < 8592293891 then (if k < 8592293890 then 1847387 else 1585275) else (if k < 8592293954 then 241 else 3145902)) else (if k < 8606711873 then (if k < 8594128906 then 1573040 else 3145908) else (if k < 8606711874 then 4852810 else 134258))) else (if k < 8606744649 then (if k < 8606744641 then (if k < 8606711882 then 524474 else 1707187) else (if k < 8606744642 then 126 else 131260)) else (if k < 8608808962 then (if k < 8606974018 then 1704139 else 1704112) else (if k < 8608808963 then 125 else 194)))) else (if k < 9664200706 then (if k < 9663971330 then (if k < 9663741961 then (if k < 9663741954 then 1573048 else 1966502) else (if k < 9663742024 then 3146006 else 393646)) else (if k < 9663971393 then (if k < 9663971337 then 278 else 1585435) else (if k < 9663971904 then 457 else 24791))) else (if k < 9666035777 then (if k < 9665806345 then (if k < 9665806338 then 393496 else 3149254) else (if k < 9666035714 then 1573321 else 3146158)) else (if k < 9667870729 then (if k < 9666036225 then 1600540 else 15564) else (if k < 9680486465 then 1990682 else 786640))))))

private def routeCodePart7 (k : ℕ) : ℕ :=
  (if k < 68719542800 then (if k < 68719509514 then (if k < 17180164098 then (if k < 17179934722 then (if k < 9682550786 then (if k < 9680715841 then 27852 else 1600716) else (if k < 9682550793 then 789696 else 3287)) else (if k < 17179934785 then (if k < 17179934729 then 277 else 1978648) else (if k < 17179935296 then 393652 else 24803))) else (if k < 17196679233 then (if k < 17181999617 then (if k < 17181999106 then 280 else 3146164) else (if k < 17184063490 then 12500 else 393241)) else (if k < 68719509512 then (if k < 17198743554 then 212 else 3299) else (if k < 68719509513 then 417857 else 393315)))) else (if k < 68719510033 then (if k < 68719509585 then (if k < 68719509521 then (if k < 68719509515 then 393322 else 393360) else (if k < 68719509522 then 405873 else 393622)) else (if k < 68719510025 then (if k < 68719510024 then 393414 else 2362442) else (if k < 68719510026 then 786554 else 393370))) else (if k < 68719542289 then (if k < 68719542282 then (if k < 68719542281 then 179 else 405617) else (if k < 68719542288 then 393366 else 12417)) else (if k < 68719542792 then (if k < 68719542352 then 214 else 1966260) else (if k < 68719542793 then 405629 else 393412))))) else (if k < 68719771658 then (if k < 68719739393 then (if k < 68719738884 then (if k < 68719738882 then (if k < 68719738881 then 189 else 65) else (if k < 68719738883 then 101 else 131)) else (if k < 68719738891 then (if k < 68719738890 then 243 else 393585) else (if k < 68719738954 then 393649 else 3145926))) else (if k < 68719743489 then (if k < 68719739395 then (if k < 68719739394 then 3145802 else 114) else (if k < 68719739402 then 186 else 1573043)) else (if k < 68719771651 then (if k < 68719771650 then 3145818 else 393329) else (if k < 68719771657 then 393393 else 124)))) else (if k < 68720001090 then (if k < 68719772169 then (if k < 68719772161 then (if k < 68719771721 then 185 else 3539145) else (if k < 68719772162 then 786558 else 393404)) else (if k < 68720001026 then (if k < 68719776256 then 210 else 2764891) else (if k < 68720001027 then 129 else 226))) else (if k < 68721836042 then (if k < 68721573906 then (if k < 68720001538 then 3539124 else 1573053) else (if k < 68721606673 then 3539111 else 1966254)) else (if k < 68736253962 then (if k < 68736253961 then 3539118 else 4063306) else (if k < 68736253963 then 917618 else 789690))))))

private def routeCodePart8 (k : ℕ) : ℕ :=
  (if k < 549755846728 then (if k < 69795577865 then (if k < 69793284112 then (if k < 68736516098 then (if k < 68736286730 then (if k < 68736286729 then 3259 else 393342) else (if k < 68736286737 then 786620 else 190)) else (if k < 68736516106 then (if k < 68736516099 then 786557 else 393410) else (if k < 69793284105 then 1573054 else 393670))) else (if k < 69793513985 then (if k < 69793513474 then (if k < 69793284616 then 1966516 else 155840) else (if k < 69793513481 then 3146182 else 3539401)) else (if k < 69793742913 then (if k < 69793742850 then 24784 else 3539380) else (if k < 69793743361 then 1585178 else 134356)))) else (if k < 77309706753 then (if k < 77309476866 then (if k < 69810257922 then (if k < 69810028553 then 1572892 else 3280) else (if k < 69810257929 then 134336 else 1573068)) else (if k < 77309706242 then (if k < 77309476873 then 1966503 else 1966510) else (if k < 77309706305 then 3539374 else 1597468))) else (if k < 77326221321 then (if k < 77311770626 then (if k < 77311541257 then 1728716 else 1575964) else (if k < 77326221314 then 26 else 192)) else (if k < 137439248393 then (if k < 77326450690 then 1707212 else 1728724) else (if k < 137439477762 then 1981466 else 1585177))))) else (if k < 549757911050 then (if k < 549756076098 then (if k < 549755879496 then (if k < 549755846730 then (if k < 549755846729 then 2493514 else 917626) else (if k < 549755846737 then 917658 else 131251)) else (if k < 549755879504 then (if k < 549755879497 then 536701 else 524484) else (if k < 549756076097 then 131261 else 3276874))) else (if k < 549756108866 then (if k < 549756076106 then (if k < 549756076099 then 527474 else 131258) else (if k < 549756108865 then 1704115 else 917630)) else (if k < 549756338242 then (if k < 549756108873 then 524476 else 131282) else (if k < 549757911049 then 1704125 else 3932234)))) else (if k < 549758173194 then (if k < 549757943818 then (if k < 549757911058 then (if k < 549757911051 then 786546 else 786618) else (if k < 549757943817 then 187 else 524414)) else (if k < 549758173186 then (if k < 549757943825 then 917692 else 131262) else (if k < 549758173187 then 917629 else 524482))) else (if k < 550830080065 then (if k < 550829850689 then (if k < 550829621320 then 1704126 else 24768) else (if k < 550829850696 then 12496 else 24780)) else (if k < 550831915010 then (if k < 550831685641 then 3284 else 134352) else (if k < 550831915017 then 3264 else 1704140))))))

private def routeCodePart9 (k : ℕ) : ℕ :=
  (if k < 35185446092817 then (if k < 35185445863441 then (if k < 618475814914 then (if k < 558348107778 then (if k < 558347878402 then (if k < 558346043457 then 1576148 else 1597644) else (if k < 558347878409 then 524480 else 131276)) else (if k < 618475585538 then (if k < 618475356169 then 1597652 else 798912) else (if k < 618475585545 then 786624 else 215))) else (if k < 35185445863432 then (if k < 35185445863426 then (if k < 35185445863425 then 1585379 else 324) else (if k < 35185445863427 then 335 else 392)) else (if k < 35185445863434 then (if k < 35185445863433 then 786757 else 786806) else (if k < 35185445863440 then 478 else 375)))) else (if k < 35185445896208 then (if k < 35185445863504 then (if k < 35185445863496 then (if k < 35185445863448 then 451 else 143809) else (if k < 35185445863497 then 134520 else 479)) else (if k < 35185445896194 then (if k < 35185445864008 then 480 else 225) else (if k < 35185445896201 then 424 else 425))) else (if k < 35185446092803 then (if k < 35185446092801 then (if k < 35185445896264 then 427 else 428) else (if k < 35185446092802 then 3146053 else 365)) else (if k < 35185446092809 then (if k < 35185446092808 then 393 else 2097481) else (if k < 35185446092810 then 342 else 409))))) else (if k < 35185446355009 then (if k < 35185446093384 then (if k < 35185446092872 then (if k < 35185446092865 then (if k < 35185446092864 then 799137 else 3402) else (if k < 35185446092866 then 134522 else 3482)) else (if k < 35185446093376 then (if k < 35185446092873 then 799092 else 463) else (if k < 35185446093377 then 138367 else 6360))) else (if k < 35185446125633 then (if k < 35185446125577 then (if k < 35185446125570 then 931290 else 1573289) else (if k < 35185446125584 then 461 else 1585591)) else (if k < 35185446354946 then (if k < 35185446125640 then 1573337 else 462) else (if k < 35185446354953 then 1573291 else 143799)))) else (if k < 35185447928329 then (if k < 35185447927818 then (if k < 35185447927816 then (if k < 35185446355520 then 484 else 12517) else (if k < 35185447927817 then 330 else 378)) else (if k < 35185447927825 then (if k < 35185447927824 then 410 else 12669) else (if k < 35185447928328 then 131524 else 399487))) else (if k < 35185447961096 then (if k < 35185447960585 then (if k < 35185447928336 then 399576 else 13765) else (if k < 35185447960592 then 473 else 1573348)) else (if k < 35185448189961 then (if k < 35185448189954 then 143578 else 1573292) else (if k < 35185448190024 then 1573326 else 25047))))))

private def routeCodePart10 (k : ℕ) : ℕ :=
  (if k < 35192962285569 then (if k < 35192962056202 then (if k < 35185462870088 then (if k < 35185462607945 then (if k < 35185450024976 then (if k < 35185448190472 then 218 else 131285) else (if k < 35185462607944 then 25059 else 530559)) else (if k < 35185462640712 then (if k < 35185462607952 then 530648 else 12741) else (if k < 35185462870081 then 12506 else 131290))) else (if k < 35192962056194 then (if k < 35185464705040 then (if k < 35185464705033 then 213 else 917722) else (if k < 35192962056193 then 229 else 2359621)) else (if k < 35192962056200 then (if k < 35192962056195 then 393581 else 393609) else (if k < 35192962056201 then 5517641 else 786774)))) else (if k < 35192962056768 then (if k < 35192962056258 then (if k < 35192962056256 then (if k < 35192962056209 then 393625 else 143777) else (if k < 35192962056257 then 2359626 else 396666)) else (if k < 35192962056265 then (if k < 35192962056264 then 396698 else 143732) else (if k < 35192962056328 then 393679 else 159168))) else (if k < 35192962088969 then (if k < 35192962056776 then (if k < 35192962056769 then 4223 else 4312) else (if k < 35192962088962 then 143834 else 434)) else (if k < 35192962089032 then (if k < 35192962089025 then 431 else 3507) else (if k < 35192962089536 then 432 else 13509))))) else (if k < 35192964120585 then (if k < 35192962318338 then (if k < 35192962285633 then (if k < 35192962285571 then (if k < 35192962285570 then 329 else 344) else (if k < 35192962285578 then 415 else 417)) else (if k < 35192962285697 then (if k < 35192962285634 then 393588 else 418) else (if k < 35192962286145 then 15808 else 474))) else (if k < 35192962547714 then (if k < 35192962318401 then (if k < 35192962318345 then 1573295 else 131530) else (if k < 35192962318912 then 459 else 12757)) else (if k < 35192964120578 then (if k < 35192964120577 then 396 else 3539274) else (if k < 35192964120579 then 393586 else 3514)))) else (if k < 35192964153353 then (if k < 35192964121089 then (if k < 35192964120649 then (if k < 35192964120586 then 131454 else 444) else (if k < 35192964121088 then 799184 else 3295307)) else (if k < 35192964121097 then (if k < 35192964121090 then 7296 else 397503) else (if k < 35192964153346 then 13777 else 1576371))) else (if k < 35192964383233 then (if k < 35192964382722 then (if k < 35192964153857 then 1573323 else 132305) else (if k < 35192964382785 then 1573296 else 15820)) else (if k < 35192978800704 then (if k < 35192966217737 then 1243 else 131540) else (if k < 35192978800705 then 3164235 else 138368))))))

private def routeCodePart11 (k : ℕ) : ℕ :=
  (if k < 35253091860993 then (if k < 35253091631113 then (if k < 35253091598345 then (if k < 35192979062849 then (if k < 35192978833473 then (if k < 35192978800713 then 528575 else 12753) else (if k < 35192978833480 then 1233 else 13531)) else (if k < 35192980897801 then (if k < 35192980897794 then 1585371 else 1221) else (if k < 35253091598344 then 1586645 else 1969482))) else (if k < 35253091598416 then (if k < 35253091598352 then (if k < 35253091598346 then 393594 else 393626) else (if k < 35253091598353 then 405885 else 393668)) else (if k < 35253091598857 then (if k < 35253091598856 then 156096 else 787583) else (if k < 35253091598864 then 394456 else 406981)))) else (if k < 35253091827785 then (if k < 35253091827714 then (if k < 35253091631624 then (if k < 35253091631120 then 435 else 445) else (if k < 35253091827713 then 406725 else 3542346)) else (if k < 35253091827721 then (if k < 35253091827715 then 370 else 442) else (if k < 35253091827722 then 786814 else 393660))) else (if k < 35253091828233 then (if k < 35253091828225 then (if k < 35253091828224 then 524752 else 3578955) else (if k < 35253091828226 then 4224 else 4287)) else (if k < 35253091860482 then (if k < 35253091832320 then 406993 else 4188) else (if k < 35253091860489 then 1573299 else 466))))) else (if k < 35734127935561 then (if k < 35253108342793 then (if k < 35253092090369 then (if k < 35253092089858 then (if k < 35253091861000 then 406737 else 13523) else (if k < 35253092089921 then 1573309 else 15828)) else (if k < 35253093924873 then (if k < 35253093662737 then 1245 else 405952) else (if k < 35253108342792 then 1728972 else 3972171))) else (if k < 35253108375568 then (if k < 35253108342801 then (if k < 35253108342794 then 793728 else 793791) else (if k < 35253108375561 then 405980 else 394449)) else (if k < 35253108604937 then (if k < 35253108604930 then 13533 else 394437) else (if k < 35734127935560 then 1235 else 918655)))) else (if k < 35734128197704 then (if k < 35734128164929 then (if k < 35734127968328 then (if k < 35734127935568 then 525528 else 405957) else (if k < 35734128164928 then 537797 else 3710027)) else (if k < 35734128164937 then (if k < 35734128164930 then 135296 else 135359) else (if k < 35734128197697 then 405969 else 537809))) else (if k < 35734129999882 then (if k < 35734129999880 then (if k < 35734128427073 then 144595 else 132317) else (if k < 35734129999881 then 16459 else 924800)) else (if k < 35734130032649 then (if k < 35734129999889 then 790719 else 12764) else (if k < 35734130262018 then 931025 else 525509))))))

private def routeCodePart12 (k : ℕ) : ℕ :=
  (if k < 281476050747401 then (if k < 281476050485832 then (if k < 281476050485312 then (if k < 281476050485256 then (if k < 281476050485250 then (if k < 281476050485249 then 132307 else 4063557) else (if k < 281476050485251 then 917869 else 524681)) else (if k < 281476050485258 then (if k < 281476050485257 then 2359625 else 917846) else (if k < 281476050485265 then 524697 else 12705))) else (if k < 281476050485321 then (if k < 281476050485314 then (if k < 281476050485313 then 920906 else 920954) else (if k < 281476050485320 then 527770 else 12660)) else (if k < 281476050485824 then (if k < 281476050485384 then 524751 else 28096) else (if k < 281476050485825 then 127 else 216)))) else (if k < 281476050714626 then (if k < 281476050518081 then (if k < 281476050518025 then (if k < 281476050518018 then 12762 else 131506) else (if k < 281476050518032 then 131503 else 12684)) else (if k < 281476050518592 then (if k < 281476050518088 then 134579 else 131504) else (if k < 281476050714625 then 12485 else 5505353))) else (if k < 281476050714690 then (if k < 281476050714634 then (if k < 281476050714627 then 524632 else 131487) else (if k < 281476050714689 then 131489 else 524660)) else (if k < 281476050715201 then (if k < 281476050714753 then 131490 else 146880) else (if k < 281476050747394 then 131546 else 1704367))))) else (if k < 281476052582409 then (if k < 281476052549641 then (if k < 281476050976770 then (if k < 281476050747520 then (if k < 281476050747457 then 458 else 131531) else (if k < 281476050747968 then 1716692 else 469)) else (if k < 281476052549634 then (if k < 281476052549633 then 1585548 else 5243210) else (if k < 281476052549635 then 524658 else 134586))) else (if k < 281476052550145 then (if k < 281476052549705 then (if k < 281476052549642 then 143742 else 131516) else (if k < 281476052550144 then 786896 else 542795)) else (if k < 281476052550153 then (if k < 281476052550146 then 6272 else 396479) else (if k < 281476052582402 then 1489 else 1707443)))) else (if k < 281476067229760 then (if k < 281476052811778 then (if k < 281476052582913 then (if k < 281476052582472 then 1704395 else 28108) else (if k < 281476052582920 then 131281 else 1574107)) else (if k < 281476052812289 then (if k < 281476052811841 then 1704368 else 1600972) else (if k < 281476054646793 then 219 else 468))) else (if k < 281476067262529 then (if k < 281476067229762 then (if k < 281476067229761 then 411723 else 137344) else (if k < 281476067229769 then 527551 else 465)) else (if k < 281476067491905 then (if k < 281476067262536 then 209 else 1705179) else (if k < 281476069326850 then 1586395 else 197))))))

private def routeCodePart13 (k : ℕ) : ℕ :=
  (if k < 281543696220672 then (if k < 281483568742403 then (if k < 281483566678593 then (if k < 281483566678026 then (if k < 281483566678018 then (if k < 281483566678017 then 1573333 else 1978697) else (if k < 281483566678019 then 786776 else 786847)) else (if k < 281483566678082 then (if k < 281483566678081 then 786849 else 786804) else (if k < 281483566678145 then 917922 else 802240))) else (if k < 281483566711360 then (if k < 281483566710793 then (if k < 281483566710786 then 786906 else 438) else (if k < 281483566710849 then 439 else 440)) else (if k < 281483566940162 then (if k < 281483566907395 then 1585381 else 449) else (if k < 281483568742402 then 1704375 else 381)))) else (if k < 281483583455297 then (if k < 281483568775233 then (if k < 281483568742914 then (if k < 281483568742466 then 450 else 921024) else (if k < 281483568775170 then 132549 else 1573304)) else (if k < 281483570839554 then (if k < 281483568775681 then 3543 else 1704149) else (if k < 281483583422530 then 3555 else 453))) else (if k < 281543696220163 then (if k < 281543696220161 then (if k < 281483585519618 then 1573077 else 1573093) else (if k < 281543696220162 then 3935562 else 789874)) else (if k < 281543696220170 then (if k < 281543696220169 then 789946 else 393598) else (if k < 281543696220233 then 786876 else 3536))))) else (if k < 281543698546690 then (if k < 281543696449539 then (if k < 281543696252930 then (if k < 281543696220674 then (if k < 281543696220673 then 5523531 else 393344) else (if k < 281543696220681 then 393407 else 394705)) else (if k < 281543696253448 then (if k < 281543696252937 then 3515 else 446) else (if k < 281543696449538 then 1574109 else 393597))) else (if k < 281543696482369 then (if k < 281543696450050 then (if k < 281543696449602 then 393666 else 134592) else (if k < 281543696482306 then 394693 else 1573310)) else (if k < 281543698284554 then (if k < 281543696482817 then 1573324 else 1586387) else (if k < 281543698317321 then 448 else 460)))) else (if k < 282024732557376 then (if k < 281543712964618 then (if k < 281543712964610 then (if k < 281543712964609 then 1600980 else 1984587) else (if k < 281543712964611 then 399490 else 399590)) else (if k < 281543712997385 then (if k < 281543712997378 then 393692 else 1244) else (if k < 281543713226754 then 1574099 else 1586397))) else (if k < 282024732590152 then (if k < 282024732557378 then (if k < 282024732557377 then 5654603 else 524416) else (if k < 282024732557385 then 132287 else 393681)) else (if k < 282024732819521 then (if k < 282024732786754 then 1705181 else 393669) else (if k < 282024734621697 then 1717459 else 2115659))))))

private def routeCodePart14 (k : ℕ) : ℕ :=
  (if k < 2251800887722504 then (if k < 2251800887492624 then (if k < 2251800887459850 then (if k < 282024734654473 then (if k < 282024734621706 then (if k < 282024734621699 then 4226 else 4326) else (if k < 282024734654466 then 476 else 132316)) else (if k < 2251800887459848 then (if k < 282024734883842 then 1705171 else 1717469) else (if k < 2251800887459849 then 917834 else 917882))) else (if k < 2251800887460360 then (if k < 2251800887459857 then (if k < 2251800887459856 then 524698 else 536957) else (if k < 2251800887459920 then 524740 else 25024)) else (if k < 2251800887460368 then (if k < 2251800887460361 then 786559 else 393432) else (if k < 2251800887492617 then 538053 else 131507)))) else (if k < 2251800887689728 then (if k < 2251800887689219 then (if k < 2251800887689217 then (if k < 2251800887493128 then 131517 else 405701) else (if k < 2251800887689218 then 5246282 else 527730)) else (if k < 2251800887689226 then (if k < 2251800887689225 then 131514 else 917886) else (if k < 2251800887689289 then 524732 else 12752))) else (if k < 2251800887721986 then (if k < 2251800887689730 then (if k < 2251800887689729 then 936011 else 3200) else (if k < 2251800887689737 then 3263 else 538065)) else (if k < 2251800887722056 then (if k < 2251800887721993 then 1704371 else 1704402) else (if k < 2251800887722497 then 25036 else 405713))))) else (if k < 2251808403652610 then (if k < 2251800904204297 then (if k < 2251800889524241 then (if k < 2251800887951425 then (if k < 2251800887951362 then 12499 else 1704381) else (if k < 2251800887951873 then 3540 else 221)) else (if k < 2251800889786377 then (if k < 2251800889557008 then 537024 else 1576404) else (if k < 2251800904204296 then 1597900 else 18507))) else (if k < 2251800904237072 then (if k < 2251800904204305 then (if k < 2251800904204298 then 792704 else 792767) else (if k < 2251800904237065 then 537052 else 393425)) else (if k < 2251800904466441 then (if k < 2251800904466434 then 12509 else 393413) else (if k < 2251808403652609 then 211 else 3932490)))) else (if k < 2251808403653129 then (if k < 2251808403652681 then (if k < 2251808403652617 then (if k < 2251808403652611 then 786802 else 786874) else (if k < 2251808403652618 then 524670 else 917948)) else (if k < 2251808403653121 then (if k < 2251808403653120 then 464 else 4868171) else (if k < 2251808403653122 then 128 else 191))) else (if k < 2251808403685889 then (if k < 2251808403685378 then (if k < 2251808403657216 then 525777 else 92) else (if k < 2251808403685385 then 443 else 131518)) else (if k < 2251808403881987 then (if k < 2251808403881986 then 12508 else 917885) else (if k < 2251808403882050 then 524738 else 3520))))))

private def routeCodePart15 (k : ℕ) : ℕ :=
  (if k < 18014399583256656 then (if k < 2251868533456905 then (if k < 2251808420397058 then (if k < 2251808405717002 then (if k < 2251808403914817 then (if k < 2251808403914754 then 525765 else 1704382) else (if k < 2251808403915265 then 3532 else 1585363)) else (if k < 2251808405979138 then (if k < 2251808405749769 then 524736 else 131532) else (if k < 2251808420397057 then 1597908 else 4889675))) else (if k < 2251808420429833 then (if k < 2251808420397066 then (if k < 2251808420397059 then 134274 else 6374) else (if k < 2251808420429826 then 524764 else 220)) else (if k < 2251868533194769 then (if k < 2251808420659202 then 1573075 else 1585373) else (if k < 2251868533424138 then 799168 else 786880)))) else (if k < 2252349569761282 then (if k < 2252349569531914 then (if k < 2252349569531912 then (if k < 2251868533686274 then 471 else 483) else (if k < 2252349569531913 then 5261387 else 917632)) else (if k < 2252349569564681 then (if k < 2252349569531921 then 917695 else 800220) else (if k < 2252349569761281 then 930012 else 2508875))) else (if k < 2252349569794057 then (if k < 2252349569761290 then (if k < 2252349569761283 then 131202 else 131302) else (if k < 2252349569794050 then 787932 else 917724)) else (if k < 18014399583256648 then (if k < 2252349570023426 then 1256 else 1255) else (if k < 18014399583256649 then 917631 else 524504))))) else (if k < 18014399585583113 then (if k < 18014399583748161 then (if k < 18014399583486018 then (if k < 18014399583486016 then (if k < 18014399583289416 then 537029 else 536773) else (if k < 18014399583486017 then 804939 else 134272)) else (if k < 18014399583518785 then (if k < 18014399583486025 then 134335 else 537041) else (if k < 18014399583518792 then 536785 else 143571))) else (if k < 18014399585320977 then (if k < 18014399585320969 then (if k < 18014399585320968 then 131293 else 149579) else (if k < 18014399585320970 then 923776 else 789695)) else (if k < 18014399585353744 then (if k < 18014399585353737 then 143836 else 524497) else (if k < 18014399585583106 then 143581 else 524485)))) else (if k < 18014407099711553 then (if k < 18014407099449417 then (if k < 18014407099449409 then (if k < 18014407099449408 then 131283 else 1743947) else (if k < 18014407099449410 then 131200 else 131263)) else (if k < 18014407099482184 then (if k < 18014407099482177 then 524753 else 143580) else (if k < 18014407099678786 then 1704157 else 524741))) else (if k < 18014407101513738 then (if k < 18014407101513730 then (if k < 18014407101513729 then 1716435 else 4758603) else (if k < 18014407101513731 then 3202 else 787686)) else (if k < 18014407101546505 then (if k < 18014407101546498 then 131548 else 131292) else (if k < 18014407101775874 then 1704147 else 1716445))))))

private def routeCodePart16 (k : ℕ) : ℕ :=
  (if k < 144115737831931969 then (if k < 18014467229220866 then (if k < 18014467228991505 then (if k < 18014467228991497 then 144459 else (if k < 18014467228991498 then 786560 else 918719)) else (if k < 18014467229024272 then (if k < 18014467229024265 then 931292 else 931036) else (if k < 18014467229220865 then 1705191 else 75))) else (if k < 18014467229253634 then (if k < 18014467229220874 then (if k < 18014467229220867 then 130 else 230) else (if k < 18014467229224961 then 919004 else 4718684)) else (if k < 18014467229483010 then (if k < 18014467229253641 then 918748 else 232) else (if k < 144115256795595265 then 1585383 else 4784220)))) else (if k < 1153202988173525001 then (if k < 1152956690052939784 then (if k < 1152956690052710401 then (if k < 144115737833766921 then 4980828 else 5898332) else (if k < 1152956690052710402 then 336 else 500)) else (if k < 1152956697569132546 then (if k < 1152956690052939785 then 345 else 501) else (if k < 1152956697569132553 then 502 else 274935))) else (if k < 9223407289948438537 then (if k < 1153202988175589441 then (if k < 1153202988173754370 then 503 else 504) else (if k < 1153203048305131529 then 802297 else 12793)) else (if k < 9225623905388199938 then (if k < 9223653580553060354 then 505 else 265722) else (if k < 4722384497336874434561 then 506 else 93)))))

def routeCode (k : ℕ) : ℕ :=
  (if k < 68736253970 then (if k < 1074004042 then (if k < 524354 then (if k < 65610 then routeCodePart0 k else routeCodePart1 k) else (if k < 16842825 then routeCodePart2 k else routeCodePart3 k)) else (if k < 8590196747 then (if k < 1090781257 then routeCodePart4 k else routeCodePart5 k) else (if k < 9680486472 then routeCodePart6 k else routeCodePart7 k))) else (if k < 35734130262025 then (if k < 35185448190465 then (if k < 558345814088 then routeCodePart8 k else routeCodePart9 k) else (if k < 35192978800706 then routeCodePart10 k else routeCodePart11 k)) else (if k < 282024734621698 then (if k < 281476069326857 then routeCodePart12 k else routeCodePart13 k) else (if k < 2251808403882498 then routeCodePart14 k else (if k < 18014467228991496 then routeCodePart15 k else routeCodePart16 k)))))

private def perm0 : Equiv.Perm (Fin 5) where
  toFun := ![0,1,2,3,4]
  invFun := ![0,1,2,3,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm1 : Equiv.Perm (Fin 5) where
  toFun := ![0,1,2,4,3]
  invFun := ![0,1,2,4,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm2 : Equiv.Perm (Fin 5) where
  toFun := ![0,1,3,2,4]
  invFun := ![0,1,3,2,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm3 : Equiv.Perm (Fin 5) where
  toFun := ![0,1,3,4,2]
  invFun := ![0,1,4,2,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm4 : Equiv.Perm (Fin 5) where
  toFun := ![0,1,4,2,3]
  invFun := ![0,1,3,4,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm5 : Equiv.Perm (Fin 5) where
  toFun := ![0,1,4,3,2]
  invFun := ![0,1,4,3,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm6 : Equiv.Perm (Fin 5) where
  toFun := ![0,2,1,3,4]
  invFun := ![0,2,1,3,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm7 : Equiv.Perm (Fin 5) where
  toFun := ![0,2,1,4,3]
  invFun := ![0,2,1,4,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm8 : Equiv.Perm (Fin 5) where
  toFun := ![0,2,3,1,4]
  invFun := ![0,3,1,2,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm9 : Equiv.Perm (Fin 5) where
  toFun := ![0,2,3,4,1]
  invFun := ![0,4,1,2,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm10 : Equiv.Perm (Fin 5) where
  toFun := ![0,2,4,1,3]
  invFun := ![0,3,1,4,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm11 : Equiv.Perm (Fin 5) where
  toFun := ![0,2,4,3,1]
  invFun := ![0,4,1,3,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm12 : Equiv.Perm (Fin 5) where
  toFun := ![0,3,1,2,4]
  invFun := ![0,2,3,1,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm13 : Equiv.Perm (Fin 5) where
  toFun := ![0,3,1,4,2]
  invFun := ![0,2,4,1,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm14 : Equiv.Perm (Fin 5) where
  toFun := ![0,3,2,1,4]
  invFun := ![0,3,2,1,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm15 : Equiv.Perm (Fin 5) where
  toFun := ![0,3,2,4,1]
  invFun := ![0,4,2,1,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm16 : Equiv.Perm (Fin 5) where
  toFun := ![0,3,4,1,2]
  invFun := ![0,3,4,1,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm17 : Equiv.Perm (Fin 5) where
  toFun := ![0,3,4,2,1]
  invFun := ![0,4,3,1,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm18 : Equiv.Perm (Fin 5) where
  toFun := ![0,4,1,2,3]
  invFun := ![0,2,3,4,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm19 : Equiv.Perm (Fin 5) where
  toFun := ![0,4,1,3,2]
  invFun := ![0,2,4,3,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm20 : Equiv.Perm (Fin 5) where
  toFun := ![0,4,2,1,3]
  invFun := ![0,3,2,4,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm21 : Equiv.Perm (Fin 5) where
  toFun := ![0,4,2,3,1]
  invFun := ![0,4,2,3,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm22 : Equiv.Perm (Fin 5) where
  toFun := ![0,4,3,1,2]
  invFun := ![0,3,4,2,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm23 : Equiv.Perm (Fin 5) where
  toFun := ![0,4,3,2,1]
  invFun := ![0,4,3,2,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm24 : Equiv.Perm (Fin 5) where
  toFun := ![1,0,2,3,4]
  invFun := ![1,0,2,3,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm25 : Equiv.Perm (Fin 5) where
  toFun := ![1,0,2,4,3]
  invFun := ![1,0,2,4,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm26 : Equiv.Perm (Fin 5) where
  toFun := ![1,0,3,2,4]
  invFun := ![1,0,3,2,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm27 : Equiv.Perm (Fin 5) where
  toFun := ![1,0,3,4,2]
  invFun := ![1,0,4,2,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm28 : Equiv.Perm (Fin 5) where
  toFun := ![1,0,4,2,3]
  invFun := ![1,0,3,4,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm29 : Equiv.Perm (Fin 5) where
  toFun := ![1,0,4,3,2]
  invFun := ![1,0,4,3,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm30 : Equiv.Perm (Fin 5) where
  toFun := ![1,2,0,3,4]
  invFun := ![2,0,1,3,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm31 : Equiv.Perm (Fin 5) where
  toFun := ![1,2,0,4,3]
  invFun := ![2,0,1,4,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm32 : Equiv.Perm (Fin 5) where
  toFun := ![1,2,3,0,4]
  invFun := ![3,0,1,2,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm33 : Equiv.Perm (Fin 5) where
  toFun := ![1,2,3,4,0]
  invFun := ![4,0,1,2,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm34 : Equiv.Perm (Fin 5) where
  toFun := ![1,2,4,0,3]
  invFun := ![3,0,1,4,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm35 : Equiv.Perm (Fin 5) where
  toFun := ![1,2,4,3,0]
  invFun := ![4,0,1,3,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm36 : Equiv.Perm (Fin 5) where
  toFun := ![1,3,0,2,4]
  invFun := ![2,0,3,1,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm37 : Equiv.Perm (Fin 5) where
  toFun := ![1,3,0,4,2]
  invFun := ![2,0,4,1,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm38 : Equiv.Perm (Fin 5) where
  toFun := ![1,3,2,0,4]
  invFun := ![3,0,2,1,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm39 : Equiv.Perm (Fin 5) where
  toFun := ![1,3,2,4,0]
  invFun := ![4,0,2,1,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm40 : Equiv.Perm (Fin 5) where
  toFun := ![1,3,4,0,2]
  invFun := ![3,0,4,1,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm41 : Equiv.Perm (Fin 5) where
  toFun := ![1,3,4,2,0]
  invFun := ![4,0,3,1,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm42 : Equiv.Perm (Fin 5) where
  toFun := ![1,4,0,2,3]
  invFun := ![2,0,3,4,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm43 : Equiv.Perm (Fin 5) where
  toFun := ![1,4,0,3,2]
  invFun := ![2,0,4,3,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm44 : Equiv.Perm (Fin 5) where
  toFun := ![1,4,2,0,3]
  invFun := ![3,0,2,4,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm45 : Equiv.Perm (Fin 5) where
  toFun := ![1,4,2,3,0]
  invFun := ![4,0,2,3,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm46 : Equiv.Perm (Fin 5) where
  toFun := ![1,4,3,0,2]
  invFun := ![3,0,4,2,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm47 : Equiv.Perm (Fin 5) where
  toFun := ![1,4,3,2,0]
  invFun := ![4,0,3,2,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm48 : Equiv.Perm (Fin 5) where
  toFun := ![2,0,1,3,4]
  invFun := ![1,2,0,3,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm49 : Equiv.Perm (Fin 5) where
  toFun := ![2,0,1,4,3]
  invFun := ![1,2,0,4,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm50 : Equiv.Perm (Fin 5) where
  toFun := ![2,0,3,1,4]
  invFun := ![1,3,0,2,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm51 : Equiv.Perm (Fin 5) where
  toFun := ![2,0,3,4,1]
  invFun := ![1,4,0,2,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm52 : Equiv.Perm (Fin 5) where
  toFun := ![2,0,4,1,3]
  invFun := ![1,3,0,4,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm53 : Equiv.Perm (Fin 5) where
  toFun := ![2,0,4,3,1]
  invFun := ![1,4,0,3,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm54 : Equiv.Perm (Fin 5) where
  toFun := ![2,1,0,3,4]
  invFun := ![2,1,0,3,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm55 : Equiv.Perm (Fin 5) where
  toFun := ![2,1,0,4,3]
  invFun := ![2,1,0,4,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm56 : Equiv.Perm (Fin 5) where
  toFun := ![2,1,3,0,4]
  invFun := ![3,1,0,2,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm57 : Equiv.Perm (Fin 5) where
  toFun := ![2,1,3,4,0]
  invFun := ![4,1,0,2,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm58 : Equiv.Perm (Fin 5) where
  toFun := ![2,1,4,0,3]
  invFun := ![3,1,0,4,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm59 : Equiv.Perm (Fin 5) where
  toFun := ![2,1,4,3,0]
  invFun := ![4,1,0,3,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm60 : Equiv.Perm (Fin 5) where
  toFun := ![2,3,0,1,4]
  invFun := ![2,3,0,1,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm61 : Equiv.Perm (Fin 5) where
  toFun := ![2,3,0,4,1]
  invFun := ![2,4,0,1,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm62 : Equiv.Perm (Fin 5) where
  toFun := ![2,3,1,0,4]
  invFun := ![3,2,0,1,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm63 : Equiv.Perm (Fin 5) where
  toFun := ![2,3,1,4,0]
  invFun := ![4,2,0,1,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm64 : Equiv.Perm (Fin 5) where
  toFun := ![2,3,4,0,1]
  invFun := ![3,4,0,1,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm65 : Equiv.Perm (Fin 5) where
  toFun := ![2,3,4,1,0]
  invFun := ![4,3,0,1,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm66 : Equiv.Perm (Fin 5) where
  toFun := ![2,4,0,1,3]
  invFun := ![2,3,0,4,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm67 : Equiv.Perm (Fin 5) where
  toFun := ![2,4,0,3,1]
  invFun := ![2,4,0,3,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm68 : Equiv.Perm (Fin 5) where
  toFun := ![2,4,1,0,3]
  invFun := ![3,2,0,4,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm69 : Equiv.Perm (Fin 5) where
  toFun := ![2,4,1,3,0]
  invFun := ![4,2,0,3,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm70 : Equiv.Perm (Fin 5) where
  toFun := ![2,4,3,0,1]
  invFun := ![3,4,0,2,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm71 : Equiv.Perm (Fin 5) where
  toFun := ![2,4,3,1,0]
  invFun := ![4,3,0,2,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm72 : Equiv.Perm (Fin 5) where
  toFun := ![3,0,1,2,4]
  invFun := ![1,2,3,0,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm73 : Equiv.Perm (Fin 5) where
  toFun := ![3,0,1,4,2]
  invFun := ![1,2,4,0,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm74 : Equiv.Perm (Fin 5) where
  toFun := ![3,0,2,1,4]
  invFun := ![1,3,2,0,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm75 : Equiv.Perm (Fin 5) where
  toFun := ![3,0,2,4,1]
  invFun := ![1,4,2,0,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm76 : Equiv.Perm (Fin 5) where
  toFun := ![3,0,4,1,2]
  invFun := ![1,3,4,0,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm77 : Equiv.Perm (Fin 5) where
  toFun := ![3,0,4,2,1]
  invFun := ![1,4,3,0,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm78 : Equiv.Perm (Fin 5) where
  toFun := ![3,1,0,2,4]
  invFun := ![2,1,3,0,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm79 : Equiv.Perm (Fin 5) where
  toFun := ![3,1,0,4,2]
  invFun := ![2,1,4,0,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm80 : Equiv.Perm (Fin 5) where
  toFun := ![3,1,2,0,4]
  invFun := ![3,1,2,0,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm81 : Equiv.Perm (Fin 5) where
  toFun := ![3,1,2,4,0]
  invFun := ![4,1,2,0,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm82 : Equiv.Perm (Fin 5) where
  toFun := ![3,1,4,0,2]
  invFun := ![3,1,4,0,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm83 : Equiv.Perm (Fin 5) where
  toFun := ![3,1,4,2,0]
  invFun := ![4,1,3,0,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm84 : Equiv.Perm (Fin 5) where
  toFun := ![3,2,0,1,4]
  invFun := ![2,3,1,0,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm85 : Equiv.Perm (Fin 5) where
  toFun := ![3,2,0,4,1]
  invFun := ![2,4,1,0,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm86 : Equiv.Perm (Fin 5) where
  toFun := ![3,2,1,0,4]
  invFun := ![3,2,1,0,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm87 : Equiv.Perm (Fin 5) where
  toFun := ![3,2,1,4,0]
  invFun := ![4,2,1,0,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm88 : Equiv.Perm (Fin 5) where
  toFun := ![3,2,4,0,1]
  invFun := ![3,4,1,0,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm89 : Equiv.Perm (Fin 5) where
  toFun := ![3,2,4,1,0]
  invFun := ![4,3,1,0,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm90 : Equiv.Perm (Fin 5) where
  toFun := ![3,4,0,1,2]
  invFun := ![2,3,4,0,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm91 : Equiv.Perm (Fin 5) where
  toFun := ![3,4,0,2,1]
  invFun := ![2,4,3,0,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm92 : Equiv.Perm (Fin 5) where
  toFun := ![3,4,1,0,2]
  invFun := ![3,2,4,0,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm93 : Equiv.Perm (Fin 5) where
  toFun := ![3,4,1,2,0]
  invFun := ![4,2,3,0,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm94 : Equiv.Perm (Fin 5) where
  toFun := ![3,4,2,0,1]
  invFun := ![3,4,2,0,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm95 : Equiv.Perm (Fin 5) where
  toFun := ![3,4,2,1,0]
  invFun := ![4,3,2,0,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm96 : Equiv.Perm (Fin 5) where
  toFun := ![4,0,1,2,3]
  invFun := ![1,2,3,4,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm97 : Equiv.Perm (Fin 5) where
  toFun := ![4,0,1,3,2]
  invFun := ![1,2,4,3,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm98 : Equiv.Perm (Fin 5) where
  toFun := ![4,0,2,1,3]
  invFun := ![1,3,2,4,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm99 : Equiv.Perm (Fin 5) where
  toFun := ![4,0,2,3,1]
  invFun := ![1,4,2,3,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm100 : Equiv.Perm (Fin 5) where
  toFun := ![4,0,3,1,2]
  invFun := ![1,3,4,2,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm101 : Equiv.Perm (Fin 5) where
  toFun := ![4,0,3,2,1]
  invFun := ![1,4,3,2,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm102 : Equiv.Perm (Fin 5) where
  toFun := ![4,1,0,2,3]
  invFun := ![2,1,3,4,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm103 : Equiv.Perm (Fin 5) where
  toFun := ![4,1,0,3,2]
  invFun := ![2,1,4,3,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm104 : Equiv.Perm (Fin 5) where
  toFun := ![4,1,2,0,3]
  invFun := ![3,1,2,4,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm105 : Equiv.Perm (Fin 5) where
  toFun := ![4,1,2,3,0]
  invFun := ![4,1,2,3,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm106 : Equiv.Perm (Fin 5) where
  toFun := ![4,1,3,0,2]
  invFun := ![3,1,4,2,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm107 : Equiv.Perm (Fin 5) where
  toFun := ![4,1,3,2,0]
  invFun := ![4,1,3,2,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm108 : Equiv.Perm (Fin 5) where
  toFun := ![4,2,0,1,3]
  invFun := ![2,3,1,4,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm109 : Equiv.Perm (Fin 5) where
  toFun := ![4,2,0,3,1]
  invFun := ![2,4,1,3,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm110 : Equiv.Perm (Fin 5) where
  toFun := ![4,2,1,0,3]
  invFun := ![3,2,1,4,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm111 : Equiv.Perm (Fin 5) where
  toFun := ![4,2,1,3,0]
  invFun := ![4,2,1,3,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm112 : Equiv.Perm (Fin 5) where
  toFun := ![4,2,3,0,1]
  invFun := ![3,4,1,2,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm113 : Equiv.Perm (Fin 5) where
  toFun := ![4,2,3,1,0]
  invFun := ![4,3,1,2,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm114 : Equiv.Perm (Fin 5) where
  toFun := ![4,3,0,1,2]
  invFun := ![2,3,4,1,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm115 : Equiv.Perm (Fin 5) where
  toFun := ![4,3,0,2,1]
  invFun := ![2,4,3,1,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm116 : Equiv.Perm (Fin 5) where
  toFun := ![4,3,1,0,2]
  invFun := ![3,2,4,1,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm117 : Equiv.Perm (Fin 5) where
  toFun := ![4,3,1,2,0]
  invFun := ![4,2,3,1,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm118 : Equiv.Perm (Fin 5) where
  toFun := ![4,3,2,0,1]
  invFun := ![3,4,2,1,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def perm119 : Equiv.Perm (Fin 5) where
  toFun := ![4,3,2,1,0]
  invFun := ![4,3,2,1,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def asPermPart0 (k : ℕ) : Equiv.Perm (Fin 5) :=
  (if k < 16 then (if k < 8 then (if k < 4 then (if k < 2 then (if k < 1 then perm0 else perm1) else (if k < 3 then perm2 else perm3)) else (if k < 6 then (if k < 5 then perm4 else perm5) else (if k < 7 then perm6 else perm7))) else (if k < 12 then (if k < 10 then (if k < 9 then perm8 else perm9) else (if k < 11 then perm10 else perm11)) else (if k < 14 then (if k < 13 then perm12 else perm13) else (if k < 15 then perm14 else perm15)))) else (if k < 24 then (if k < 20 then (if k < 18 then (if k < 17 then perm16 else perm17) else (if k < 19 then perm18 else perm19)) else (if k < 22 then (if k < 21 then perm20 else perm21) else (if k < 23 then perm22 else perm23))) else (if k < 28 then (if k < 26 then (if k < 25 then perm24 else perm25) else (if k < 27 then perm26 else perm27)) else (if k < 30 then (if k < 29 then perm28 else perm29) else (if k < 31 then perm30 else perm31)))))

private def asPermPart1 (k : ℕ) : Equiv.Perm (Fin 5) :=
  (if k < 48 then (if k < 40 then (if k < 36 then (if k < 34 then (if k < 33 then perm32 else perm33) else (if k < 35 then perm34 else perm35)) else (if k < 38 then (if k < 37 then perm36 else perm37) else (if k < 39 then perm38 else perm39))) else (if k < 44 then (if k < 42 then (if k < 41 then perm40 else perm41) else (if k < 43 then perm42 else perm43)) else (if k < 46 then (if k < 45 then perm44 else perm45) else (if k < 47 then perm46 else perm47)))) else (if k < 56 then (if k < 52 then (if k < 50 then (if k < 49 then perm48 else perm49) else (if k < 51 then perm50 else perm51)) else (if k < 54 then (if k < 53 then perm52 else perm53) else (if k < 55 then perm54 else perm55))) else (if k < 60 then (if k < 58 then (if k < 57 then perm56 else perm57) else (if k < 59 then perm58 else perm59)) else (if k < 62 then (if k < 61 then perm60 else perm61) else (if k < 63 then perm62 else perm63)))))

private def asPermPart2 (k : ℕ) : Equiv.Perm (Fin 5) :=
  (if k < 80 then (if k < 72 then (if k < 68 then (if k < 66 then (if k < 65 then perm64 else perm65) else (if k < 67 then perm66 else perm67)) else (if k < 70 then (if k < 69 then perm68 else perm69) else (if k < 71 then perm70 else perm71))) else (if k < 76 then (if k < 74 then (if k < 73 then perm72 else perm73) else (if k < 75 then perm74 else perm75)) else (if k < 78 then (if k < 77 then perm76 else perm77) else (if k < 79 then perm78 else perm79)))) else (if k < 88 then (if k < 84 then (if k < 82 then (if k < 81 then perm80 else perm81) else (if k < 83 then perm82 else perm83)) else (if k < 86 then (if k < 85 then perm84 else perm85) else (if k < 87 then perm86 else perm87))) else (if k < 92 then (if k < 90 then (if k < 89 then perm88 else perm89) else (if k < 91 then perm90 else perm91)) else (if k < 94 then (if k < 93 then perm92 else perm93) else (if k < 95 then perm94 else perm95)))))

private def asPermPart3 (k : ℕ) : Equiv.Perm (Fin 5) :=
  (if k < 108 then (if k < 102 then (if k < 99 then (if k < 97 then perm96 else (if k < 98 then perm97 else perm98)) else (if k < 100 then perm99 else (if k < 101 then perm100 else perm101))) else (if k < 105 then (if k < 103 then perm102 else (if k < 104 then perm103 else perm104)) else (if k < 106 then perm105 else (if k < 107 then perm106 else perm107)))) else (if k < 114 then (if k < 111 then (if k < 109 then perm108 else (if k < 110 then perm109 else perm110)) else (if k < 112 then perm111 else (if k < 113 then perm112 else perm113))) else (if k < 117 then (if k < 115 then perm114 else (if k < 116 then perm115 else perm116)) else (if k < 118 then perm117 else (if k < 119 then perm118 else perm119)))))

def asPerm (k : ℕ) : Equiv.Perm (Fin 5) :=
  (if k < 64 then (if k < 32 then asPermPart0 k else asPermPart1 k) else (if k < 96 then asPermPart2 k else asPermPart3 k))

private def degreesPart0 (k : ℕ) : ℕ :=
  (if k < 25 then (if k < 12 then (if k < 6 then (if k < 4 then (if k < 3 then 0 else 0) else (if k < 5 then 0 else 0)) else (if k < 10 then (if k < 9 then 0 else 0) else (if k < 11 then 0 else 0))) else (if k < 18 then (if k < 16 then (if k < 13 then 0 else 0) else (if k < 17 then 24 else 24)) else (if k < 20 then (if k < 19 then 0 else 0) else (if k < 24 then 0 else 24)))) else (if k < 65 then (if k < 33 then (if k < 27 then (if k < 26 then 24 else 24) else (if k < 32 then 0 else 24)) else (if k < 40 then (if k < 34 then 24 else 24) else (if k < 41 then 24 else 24))) else (if k < 69 then (if k < 67 then (if k < 66 then 6 else 6) else (if k < 68 then 6 else 6)) else (if k < 73 then (if k < 72 then 6 else 48) else (if k < 74 then 0 else 0)))))

private def degreesPart1 (k : ℕ) : ℕ :=
  (if k < 136 then (if k < 90 then (if k < 82 then (if k < 80 then (if k < 76 then 0 else 0) else (if k < 81 then 48 else 24)) else (if k < 88 then (if k < 83 then 0 else 0) else (if k < 89 then 48 else 24))) else (if k < 129 then (if k < 97 then (if k < 96 then 24 else 48) else (if k < 128 then 24 else 30)) else (if k < 131 then (if k < 130 then 30 else 6) else (if k < 132 then 6 else 6)))) else (if k < 153 then (if k < 144 then (if k < 138 then (if k < 137 then 54 else 30) else (if k < 139 then 6 else 6)) else (if k < 146 then (if k < 145 then 48 else 48) else (if k < 152 then 0 else 48))) else (if k < 195 then (if k < 193 then (if k < 192 then 48 else 30) else (if k < 194 then 30 else 30)) else (if k < 201 then (if k < 200 then 6 else 54) else (if k < 202 then 30 else 30)))))

private def degreesPart2 (k : ℕ) : ℕ :=
  (if k < 524 then (if k < 514 then (if k < 258 then (if k < 256 then (if k < 209 then 54 else 54) else (if k < 257 then 30 else 30)) else (if k < 265 then (if k < 264 then 30 else 54) else (if k < 513 then 30 else 8))) else (if k < 520 then (if k < 516 then (if k < 515 then 8 else 8) else (if k < 517 then 8 else 8)) else (if k < 522 then (if k < 521 then 50 else 2) else (if k < 523 then 2 else 2)))) else (if k < 544 then (if k < 531 then (if k < 529 then (if k < 528 then 2 else 50) else (if k < 530 then 26 else 2)) else (if k < 537 then (if k < 536 then 2 else 50) else (if k < 538 then 26 else 26))) else (if k < 578 then (if k < 576 then (if k < 545 then 50 else 26) else (if k < 577 then 60 else 12)) else (if k < 580 then (if k < 579 then 12 else 12) else (if k < 584 then 12 else 72)))))

private def degreesPart3 (k : ℕ) : ℕ :=
  (if k < 657 then (if k < 640 then (if k < 593 then (if k < 587 then (if k < 586 then 0 else 0) else (if k < 592 then 0 else 72)) else (if k < 600 then (if k < 594 then 24 else 0) else (if k < 601 then 72 else 24))) else (if k < 648 then (if k < 642 then (if k < 641 then 60 else 36) else (if k < 643 then 12 else 12)) else (if k < 650 then (if k < 649 then 78 else 30) else (if k < 656 then 6 else 72)))) else (if k < 1026 then (if k < 712 then (if k < 705 then (if k < 704 then 48 else 60) else (if k < 706 then 36 else 36)) else (if k < 1024 then (if k < 713 then 78 else 30) else (if k < 1025 then 32 else 32))) else (if k < 1033 then (if k < 1028 then (if k < 1027 then 8 else 8) else (if k < 1032 then 8 else 56)) else (if k < 1035 then (if k < 1034 then 32 else 8) else (if k < 1040 then 8 else 50)))))

private def degreesPart4 (k : ℕ) : ℕ :=
  (if k < 1160 then (if k < 1096 then (if k < 1088 then (if k < 1048 then (if k < 1042 then 50 else 2) else (if k < 1049 then 50 else 50)) else (if k < 1090 then (if k < 1089 then 62 else 38) else (if k < 1091 then 14 else 14))) else (if k < 1105 then (if k < 1098 then (if k < 1097 then 80 else 32) else (if k < 1104 then 8 else 74)) else (if k < 1153 then (if k < 1152 then 50 else 60) else (if k < 1154 then 60 else 12)))) else (if k < 1546 then (if k < 1538 then (if k < 1536 then (if k < 1161 then 84 else 60) else (if k < 1537 then 32 else 32)) else (if k < 1544 then (if k < 1539 then 32 else 8) else (if k < 1545 then 56 else 32))) else (if k < 1601 then (if k < 1553 then (if k < 1552 then 32 else 56) else (if k < 1600 then 56 else 62)) else (if k < 1608 then (if k < 1602 then 38 else 38) else (if k < 1609 then 80 else 32)))))

private def degreesPart5 (k : ℕ) : ℕ :=
  (if k < 4164 then (if k < 4101 then (if k < 2057 then (if k < 2050 then (if k < 2049 then 32 else 32) else (if k < 2056 then 32 else 56)) else (if k < 4099 then (if k < 4098 then 32 else 9) else (if k < 4100 then 9 else 9))) else (if k < 4114 then (if k < 4107 then (if k < 4104 then 9 else 51) else (if k < 4108 then 3 else 3)) else (if k < 4162 then (if k < 4115 then 3 else 3) else (if k < 4163 then 13 else 13)))) else (if k < 4625 then (if k < 4178 then (if k < 4170 then (if k < 4168 then 13 else 73) else (if k < 4171 then 1 else 1)) else (if k < 4618 then (if k < 4234 then 1 else 7) else (if k < 4619 then 4 else 4))) else (if k < 4680 then (if k < 4674 then (if k < 4626 then 28 else 4) else (if k < 4675 then 18 else 18)) else (if k < 4682 then (if k < 4681 then 96 else 0) else (if k < 4688 then 0 else 96)))))

private def degreesPart6 (k : ℕ) : ℕ :=
  (if k < 5192 then (if k < 4745 then (if k < 4738 then 24 else (if k < 4744 then 18 else 102)) else (if k < 5130 then (if k < 5129 then 30 else 34) else (if k < 5186 then 10 else 20))) else (if k < 8714 then (if k < 8266 then (if k < 5193 then 104 else 32) else (if k < 8713 then 9 else 35)) else (if k < 8776 then (if k < 8770 then 11 else 21) else (if k < 8777 then 105 else 33))))

def degrees (k : ℕ) : ℕ :=
  (if k < 585 then (if k < 75 then degreesPart0 k else (if k < 208 then degreesPart1 k else degreesPart2 k)) else (if k < 2048 then (if k < 1041 then degreesPart3 k else degreesPart4 k) else (if k < 4689 then degreesPart5 k else degreesPart6 k)))

private def address (e : Edges) : ℕ := (e.map fun a => 8 ^ (5 * (a / 10) + a % 10)).sum

def route (e : Edges) : Link 5 :=
  let r := asPerm (degrees ((e.map fun a => 8 ^ (a / 10)).sum))
  let c := asPerm (degrees ((e.map fun a => 8 ^ (a % 10)).sum))
  let v := routeCode (address (e.map (turn r c)))
  let t := decide ((v / 256) % 2 = 1)
  ⟨v % 256, t, (if t then c else r).trans (asPerm ((v / 512) % 128)),
    (if t then r else c).trans (asPerm (v / 65536))⟩

end LihWang.WX02.SmallReplay.Five
end
