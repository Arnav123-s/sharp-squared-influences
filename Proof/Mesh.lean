-- SPDX-License-Identifier: Apache-2.0
import Proof.Polynomials

/-!
Interval data for the one-dimensional sign tests.
-/

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 18000
namespace Layer
open Token LocalPoly

theorem ok0_16 : Calc.margin (curve false 28334198897217871282176 28334198897217871282176) = true := by decide +kernel
theorem ok0_17 : Calc.margin (curve false 85002596691653613846528 28334198897217871282176) = true := by decide +kernel
theorem ok0_18 : Calc.margin (curve false 141670994486089356410880 28334198897217871282176) = true := by decide +kernel
theorem ok0_19 : Calc.margin (curve false 198339392280525098975232 28334198897217871282176) = true := by decide +kernel
theorem ok0_20 : Calc.margin (curve false 255007790074960841539584 28334198897217871282176) = true := by decide +kernel
theorem ok0_21 : Calc.margin (curve false 311676187869396584103936 28334198897217871282176) = true := by decide +kernel
theorem ok0_22 : Calc.margin (curve false 368344585663832326668288 28334198897217871282176) = true := by decide +kernel
theorem ok0_23 : Calc.margin (curve false 425012983458268069232640 28334198897217871282176) = true := by decide +kernel
theorem ok0_24 : Calc.margin (curve false 481681381252703811796992 28334198897217871282176) = true := by decide +kernel
theorem ok0_25 : Calc.margin (curve false 538349779047139554361344 28334198897217871282176) = true := by decide +kernel
theorem ok0_26 : Calc.margin (curve false 595018176841575296925696 28334198897217871282176) = true := by decide +kernel
theorem ok0_27 : Calc.margin (curve false 651686574636011039490048 28334198897217871282176) = true := by decide +kernel
theorem ok0_28 : Calc.margin (curve false 708354972430446782054400 28334198897217871282176) = true := by decide +kernel
theorem ok0_29 : Calc.margin (curve false 765023370224882524618752 28334198897217871282176) = true := by decide +kernel
theorem ok0_30 : Calc.margin (curve false 821691768019318267183104 28334198897217871282176) = true := by decide +kernel
theorem ok0_31 : Calc.margin (curve false 878360165813754009747456 28334198897217871282176) = true := by decide +kernel
theorem ok1_128 : Calc.margin (curve true 1769116543645040838180864 106843541674925722959872) = true := by decide +kernel
theorem ok1_129 : Calc.margin (curve true 1982803626994892284100608 106843541674925722959872) = true := by decide +kernel
theorem ok1_130 : Calc.margin (curve true 2196490710344743730020352 106843541674925722959872) = true := by decide +kernel
theorem ok1_131 : Calc.margin (curve true 2410177793694595175940096 106843541674925722959872) = true := by decide +kernel
theorem ok1_132 : Calc.margin (curve true 2623864877044446621859840 106843541674925722959872) = true := by decide +kernel
theorem ok1_133 : Calc.margin (curve true 2837551960394298067779584 106843541674925722959872) = true := by decide +kernel
theorem ok1_67 : Calc.margin (curve true 3158082585419075236659200 213687083349851445919744) = true := by decide +kernel
theorem ok1_68 : Calc.margin (curve true 3585456752118778128498688 213687083349851445919744) = true := by decide +kernel
theorem ok1_69 : Calc.margin (curve true 4012830918818481020338176 213687083349851445919744) = true := by decide +kernel
theorem ok1_35 : Calc.margin (curve true 4653892168868035358097408 427374166699702891839488) = true := by decide +kernel
theorem ok1_36 : Calc.margin (curve true 5508640502267441141776384 427374166699702891839488) = true := by decide +kernel
theorem ok1_37 : Calc.margin (curve true 6363388835666846925455360 427374166699702891839488) = true := by decide +kernel
theorem ok1_38 : Calc.margin (curve true 7218137169066252709134336 427374166699702891839488) = true := by decide +kernel
theorem ok1_39 : Calc.margin (curve true 8072885502465658492813312 427374166699702891839488) = true := by decide +kernel
theorem ok1_20 : Calc.margin (curve true 9355008002564767168331776 854748333399405783678976) = true := by decide +kernel
theorem ok1_21 : Calc.margin (curve true 11064504669363578735689728 854748333399405783678976) = true := by decide +kernel
theorem ok1_11 : Calc.margin (curve true 13628749669561796086726656 1709496666798811567357952) = true := by decide +kernel
theorem ok1_3 : Calc.margin (curve true 22176233003555853923516416 6837986667195246269431808) = true := by decide +kernel

end Layer
