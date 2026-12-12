import KTheta6N.Spine.MiddleBlock00
import KTheta6N.Spine.MiddleBlock01
import KTheta6N.Spine.MiddleBlock02
import KTheta6N.Spine.MiddleBlock03
import KTheta6N.Spine.MiddleBlock04
import KTheta6N.Spine.MiddleBlock05
import KTheta6N.Spine.MiddleBlock06
import KTheta6N.Spine.MiddleBlock07
import KTheta6N.Spine.MiddleBlock08
import KTheta6N.Spine.MiddleBlock09
import KTheta6N.Spine.MiddleBlock10
import KTheta6N.Spine.MiddleBlock11
import KTheta6N.Spine.MiddleBlock12
import KTheta6N.Spine.MiddleBlock13
import KTheta6N.Spine.MiddleBlock14
import KTheta6N.Spine.MiddleBlock15

namespace KTheta6N.MiddleCell
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

theorem span_0_576 : Window (1/3) (225/16) (-10676192799/6250000000) :=
  joinWindow span_0_288 span_288_576 (by decide +kernel)

theorem span_576_1152 : Window (225/16) (111/4) (-4761192379/250000000000) :=
  joinWindow span_576_864 span_864_1152 (by decide +kernel)

theorem span_1152_1728 : Window (111/4) (373/9) (-561608857/1000000000000) :=
  joinWindow span_1152_1440 span_1440_1728 (by decide +kernel)

theorem span_1728_2304 : Window (373/9) (883/16) (726716781/500000000000) :=
  joinWindow span_1728_2016 span_2016_2304 (by decide +kernel)

theorem span_2304_2880 : Window (883/16) (620/9) (53293517/250000000000) :=
  joinWindow span_2304_2592 span_2592_2880 (by decide +kernel)

theorem span_2880_3456 : Window (620/9) (1487/18) (-377925507/500000000000) :=
  joinWindow span_2880_3168 span_3168_3456 (by decide +kernel)

theorem span_3456_4032 : Window (1487/18) (289/3) (67193567/500000000000) :=
  joinWindow span_3456_3744 span_3744_4032 (by decide +kernel)

theorem span_4032_4522 : Window (289/3) 108 (585587777/1000000000000) :=
  joinWindow span_4032_4320 span_4320_4522 (by decide +kernel)

theorem span_0_1152 : Window (1/3) (111/4) (-431808904339/250000000000) :=
  joinWindow span_0_576 span_576_1152 (by decide +kernel)

theorem span_1152_2304 : Window (111/4) (883/16) (178364941/200000000000) :=
  joinWindow span_1152_1728 span_1728_2304 (by decide +kernel)

theorem span_2304_3456 : Window (883/16) (1487/18) (-271338473/500000000000) :=
  joinWindow span_2304_2880 span_2880_3456 (by decide +kernel)

theorem span_3456_4522 : Window (1487/18) 108 (719974911/1000000000000) :=
  joinWindow span_3456_4032 span_4032_4522 (by decide +kernel)

theorem span_0_2304 : Window (1/3) (883/16) (-1726343792651/1000000000000) :=
  joinWindow span_0_1152 span_1152_2304 (by decide +kernel)

theorem span_2304_4522 : Window (883/16) 108 (35459593/200000000000) :=
  joinWindow span_2304_3456 span_3456_4522 (by decide +kernel)

theorem span_0_4522 : Window (1/3) 108 (-863083247343/500000000000) :=
  joinWindow span_0_2304 span_2304_4522 (by decide +kernel)

theorem concreteMiddle :
    KTheta.RateLower KTheta.CustomPrimeSum.middle (-(1727/1000 : ℝ)) :=
  middle_of_window span_0_4522 (by decide +kernel)

end KTheta6N.MiddleCell
