-- SPDX-License-Identifier: Apache-2.0
import Proof.Partitions
set_option maxHeartbeats 0
set_option maxRecDepth 18000
set_option Elab.async false
namespace Layer
open Token LocalPoly

theorem hleft0_73 : Calc.port (curve false 134587444761784888590336 7083549724304467820544) left0_73 = true := by decide +kernel
theorem hleft1_3 : Calc.port (curve true 22176233003555853923516416 6837986667195246269431808) left1_3 = true := by decide +kernel
theorem hleft1_5 : Calc.port (curve true 11919253002762984519368704 3418993333597623134715904) left1_5 = true := by decide +kernel
theorem hleft1_6 : Calc.port (curve true 18757239669958230788800512 3418993333597623134715904) left1_6 = true := by decide +kernel
theorem hleft1_7 : Calc.port (curve true 25595226337153477058232320 3418993333597623134715904) left1_7 = true := by decide +kernel
theorem hleft1_9 : Calc.port (curve true 6790763002366549817294848 1709496666798811567357952) left1_9 = true := by decide +kernel
theorem hleft1_10 : Calc.port (curve true 10209756335964172952010752 1709496666798811567357952) left1_10 = true := by decide +kernel
theorem hleft1_11 : Calc.port (curve true 13628749669561796086726656 1709496666798811567357952) left1_11 = true := by decide +kernel
theorem hleft1_12 : Calc.port (curve true 17047743003159419221442560 1709496666798811567357952) left1_12 = true := by decide +kernel
theorem hleft1_13 : Calc.port (curve true 20466736336757042356158464 1709496666798811567357952) left1_13 = true := by decide +kernel
theorem hleft1_18 : Calc.port (curve true 5936014668967144033615872 854748333399405783678976) left1_18 = true := by decide +kernel
theorem hleft1_19 : Calc.port (curve true 7645511335765955600973824 854748333399405783678976) left1_19 = true := by decide +kernel

end Layer
