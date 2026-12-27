-- SPDX-License-Identifier: Apache-2.0
import Proof.Partitions
set_option maxHeartbeats 0
set_option maxRecDepth 18000
set_option Elab.async false
namespace Layer
open Token LocalPoly

theorem hright0_67 : Calc.star (curve false 49584848070131274743808 7083549724304467820544) right0_67 = true := by decide +kernel
theorem hright0_68 : Calc.star (curve false 63751947518740210384896 7083549724304467820544) right0_68 = true := by decide +kernel
theorem hright0_69 : Calc.star (curve false 77919046967349146025984 7083549724304467820544) right0_69 = true := by decide +kernel
theorem hright0_70 : Calc.star (curve false 92086146415958081667072 7083549724304467820544) right0_70 = true := by decide +kernel
theorem hright1_3 : Calc.star (curve true 22176233003555853923516416 6837986667195246269431808) right1_3 = true := by decide +kernel
theorem hright1_5 : Calc.star (curve true 11919253002762984519368704 3418993333597623134715904) right1_5 = true := by decide +kernel
theorem hright1_9 : Calc.star (curve true 6790763002366549817294848 1709496666798811567357952) right1_9 = true := by decide +kernel
theorem hright1_10 : Calc.star (curve true 10209756335964172952010752 1709496666798811567357952) right1_10 = true := by decide +kernel
theorem hright1_18 : Calc.star (curve true 5936014668967144033615872 854748333399405783678976) right1_18 = true := by decide +kernel
theorem hright1_19 : Calc.star (curve true 7645511335765955600973824 854748333399405783678976) right1_19 = true := by decide +kernel
theorem hright1_32 : Calc.star (curve true 2089647168669818007060480 427374166699702891839488) right1_32 = true := by decide +kernel
theorem hright1_33 : Calc.star (curve true 2944395502069223790739456 427374166699702891839488) right1_33 = true := by decide +kernel

end Layer
