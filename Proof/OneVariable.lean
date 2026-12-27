-- SPDX-License-Identifier: Apache-2.0
import Proof.Validity
import Proof.Mesh

/-!
Arithmetic verification of the one-dimensional sign tests.
-/

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 18000
namespace Layer
open Token LocalPoly

theorem row0_16 : Panel false 28334198897217871282176 28334198897217871282176 :=
  panel_leaf (by decide +kernel) ok0_16
theorem row0_17 : Panel false 85002596691653613846528 28334198897217871282176 :=
  panel_leaf (by decide +kernel) ok0_17
theorem row0_8 : Panel false 56668397794435742564352 56668397794435742564352 :=
  panel_split row0_16 row0_17 (by decide +kernel)
theorem row0_18 : Panel false 141670994486089356410880 28334198897217871282176 :=
  panel_leaf (by decide +kernel) ok0_18
theorem row0_19 : Panel false 198339392280525098975232 28334198897217871282176 :=
  panel_leaf (by decide +kernel) ok0_19
theorem row0_9 : Panel false 170005193383307227693056 56668397794435742564352 :=
  panel_split row0_18 row0_19 (by decide +kernel)
theorem row0_4 : Panel false 113336795588871485128704 113336795588871485128704 :=
  panel_split row0_8 row0_9 (by decide +kernel)
theorem row0_20 : Panel false 255007790074960841539584 28334198897217871282176 :=
  panel_leaf (by decide +kernel) ok0_20
theorem row0_21 : Panel false 311676187869396584103936 28334198897217871282176 :=
  panel_leaf (by decide +kernel) ok0_21
theorem row0_10 : Panel false 283341988972178712821760 56668397794435742564352 :=
  panel_split row0_20 row0_21 (by decide +kernel)
theorem row0_22 : Panel false 368344585663832326668288 28334198897217871282176 :=
  panel_leaf (by decide +kernel) ok0_22
theorem row0_23 : Panel false 425012983458268069232640 28334198897217871282176 :=
  panel_leaf (by decide +kernel) ok0_23
theorem row0_11 : Panel false 396678784561050197950464 56668397794435742564352 :=
  panel_split row0_22 row0_23 (by decide +kernel)
theorem row0_5 : Panel false 340010386766614455386112 113336795588871485128704 :=
  panel_split row0_10 row0_11 (by decide +kernel)
theorem row0_2 : Panel false 226673591177742970257408 226673591177742970257408 :=
  panel_split row0_4 row0_5 (by decide +kernel)
theorem row0_24 : Panel false 481681381252703811796992 28334198897217871282176 :=
  panel_leaf (by decide +kernel) ok0_24
theorem row0_25 : Panel false 538349779047139554361344 28334198897217871282176 :=
  panel_leaf (by decide +kernel) ok0_25
theorem row0_12 : Panel false 510015580149921683079168 56668397794435742564352 :=
  panel_split row0_24 row0_25 (by decide +kernel)
theorem row0_26 : Panel false 595018176841575296925696 28334198897217871282176 :=
  panel_leaf (by decide +kernel) ok0_26
theorem row0_27 : Panel false 651686574636011039490048 28334198897217871282176 :=
  panel_leaf (by decide +kernel) ok0_27
theorem row0_13 : Panel false 623352375738793168207872 56668397794435742564352 :=
  panel_split row0_26 row0_27 (by decide +kernel)
theorem row0_6 : Panel false 566683977944357425643520 113336795588871485128704 :=
  panel_split row0_12 row0_13 (by decide +kernel)
theorem row0_28 : Panel false 708354972430446782054400 28334198897217871282176 :=
  panel_leaf (by decide +kernel) ok0_28
theorem row0_29 : Panel false 765023370224882524618752 28334198897217871282176 :=
  panel_leaf (by decide +kernel) ok0_29
theorem row0_14 : Panel false 736689171327664653336576 56668397794435742564352 :=
  panel_split row0_28 row0_29 (by decide +kernel)
theorem row0_30 : Panel false 821691768019318267183104 28334198897217871282176 :=
  panel_leaf (by decide +kernel) ok0_30
theorem row0_31 : Panel false 878360165813754009747456 28334198897217871282176 :=
  panel_leaf (by decide +kernel) ok0_31
theorem row0_15 : Panel false 850025966916536138465280 56668397794435742564352 :=
  panel_split row0_30 row0_31 (by decide +kernel)
theorem row0_7 : Panel false 793357569122100395900928 113336795588871485128704 :=
  panel_split row0_14 row0_15 (by decide +kernel)
theorem row0_3 : Panel false 680020773533228910772224 226673591177742970257408 :=
  panel_split row0_6 row0_7 (by decide +kernel)
theorem row0_1 : Panel false 453347182355485940514816 453347182355485940514816 :=
  panel_split row0_2 row0_3 (by decide +kernel)
theorem row1_128 : Panel true 1769116543645040838180864 106843541674925722959872 :=
  panel_leaf (by decide +kernel) ok1_128
theorem row1_129 : Panel true 1982803626994892284100608 106843541674925722959872 :=
  panel_leaf (by decide +kernel) ok1_129
theorem row1_64 : Panel true 1875960085319966561140736 213687083349851445919744 :=
  panel_split row1_128 row1_129 (by decide +kernel)
theorem row1_130 : Panel true 2196490710344743730020352 106843541674925722959872 :=
  panel_leaf (by decide +kernel) ok1_130
theorem row1_131 : Panel true 2410177793694595175940096 106843541674925722959872 :=
  panel_leaf (by decide +kernel) ok1_131
theorem row1_65 : Panel true 2303334252019669452980224 213687083349851445919744 :=
  panel_split row1_130 row1_131 (by decide +kernel)
theorem row1_32 : Panel true 2089647168669818007060480 427374166699702891839488 :=
  panel_split row1_64 row1_65 (by decide +kernel)
theorem row1_132 : Panel true 2623864877044446621859840 106843541674925722959872 :=
  panel_leaf (by decide +kernel) ok1_132
theorem row1_133 : Panel true 2837551960394298067779584 106843541674925722959872 :=
  panel_leaf (by decide +kernel) ok1_133
theorem row1_66 : Panel true 2730708418719372344819712 213687083349851445919744 :=
  panel_split row1_132 row1_133 (by decide +kernel)
theorem row1_67 : Panel true 3158082585419075236659200 213687083349851445919744 :=
  panel_leaf (by decide +kernel) ok1_67
theorem row1_33 : Panel true 2944395502069223790739456 427374166699702891839488 :=
  panel_split row1_66 row1_67 (by decide +kernel)
theorem row1_16 : Panel true 2517021335369520898899968 854748333399405783678976 :=
  panel_split row1_32 row1_33 (by decide +kernel)
theorem row1_68 : Panel true 3585456752118778128498688 213687083349851445919744 :=
  panel_leaf (by decide +kernel) ok1_68
theorem row1_69 : Panel true 4012830918818481020338176 213687083349851445919744 :=
  panel_leaf (by decide +kernel) ok1_69
theorem row1_34 : Panel true 3799143835468629574418432 427374166699702891839488 :=
  panel_split row1_68 row1_69 (by decide +kernel)
theorem row1_35 : Panel true 4653892168868035358097408 427374166699702891839488 :=
  panel_leaf (by decide +kernel) ok1_35
theorem row1_17 : Panel true 4226518002168332466257920 854748333399405783678976 :=
  panel_split row1_34 row1_35 (by decide +kernel)
theorem row1_8 : Panel true 3371769668768926682578944 1709496666798811567357952 :=
  panel_split row1_16 row1_17 (by decide +kernel)
theorem row1_36 : Panel true 5508640502267441141776384 427374166699702891839488 :=
  panel_leaf (by decide +kernel) ok1_36
theorem row1_37 : Panel true 6363388835666846925455360 427374166699702891839488 :=
  panel_leaf (by decide +kernel) ok1_37
theorem row1_18 : Panel true 5936014668967144033615872 854748333399405783678976 :=
  panel_split row1_36 row1_37 (by decide +kernel)
theorem row1_38 : Panel true 7218137169066252709134336 427374166699702891839488 :=
  panel_leaf (by decide +kernel) ok1_38
theorem row1_39 : Panel true 8072885502465658492813312 427374166699702891839488 :=
  panel_leaf (by decide +kernel) ok1_39
theorem row1_19 : Panel true 7645511335765955600973824 854748333399405783678976 :=
  panel_split row1_38 row1_39 (by decide +kernel)
theorem row1_9 : Panel true 6790763002366549817294848 1709496666798811567357952 :=
  panel_split row1_18 row1_19 (by decide +kernel)
theorem row1_4 : Panel true 5081266335567738249936896 3418993333597623134715904 :=
  panel_split row1_8 row1_9 (by decide +kernel)
theorem row1_20 : Panel true 9355008002564767168331776 854748333399405783678976 :=
  panel_leaf (by decide +kernel) ok1_20
theorem row1_21 : Panel true 11064504669363578735689728 854748333399405783678976 :=
  panel_leaf (by decide +kernel) ok1_21
theorem row1_10 : Panel true 10209756335964172952010752 1709496666798811567357952 :=
  panel_split row1_20 row1_21 (by decide +kernel)
theorem row1_11 : Panel true 13628749669561796086726656 1709496666798811567357952 :=
  panel_leaf (by decide +kernel) ok1_11
theorem row1_5 : Panel true 11919253002762984519368704 3418993333597623134715904 :=
  panel_split row1_10 row1_11 (by decide +kernel)
theorem row1_2 : Panel true 8500259669165361384652800 6837986667195246269431808 :=
  panel_split row1_4 row1_5 (by decide +kernel)
theorem row1_3 : Panel true 22176233003555853923516416 6837986667195246269431808 :=
  panel_leaf (by decide +kernel) ok1_3
theorem row1_1 : Panel true 15338246336360607654084608 13675973334390492538863616 :=
  panel_split row1_2 row1_3 (by decide +kernel)

end Layer
