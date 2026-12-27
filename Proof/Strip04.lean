-- SPDX-License-Identifier: Apache-2.0
import Proof.Partitions
set_option maxHeartbeats 0
set_option maxRecDepth 18000
set_option Elab.async false
namespace Layer
open Token LocalPoly

theorem hleft1_33 : Calc.port (curve true 2944395502069223790739456 427374166699702891839488) left1_33 = true := by decide +kernel
theorem hleft1_34 : Calc.port (curve true 3799143835468629574418432 427374166699702891839488) left1_34 = true := by decide +kernel
theorem hleft1_35 : Calc.port (curve true 4653892168868035358097408 427374166699702891839488) left1_35 = true := by decide +kernel
theorem hleft1_36 : Calc.port (curve true 5508640502267441141776384 427374166699702891839488) left1_36 = true := by decide +kernel
theorem hleft1_37 : Calc.port (curve true 6363388835666846925455360 427374166699702891839488) left1_37 = true := by decide +kernel
theorem hleft1_64 : Calc.port (curve true 1875960085319966561140736 213687083349851445919744) left1_64 = true := by decide +kernel
theorem hleft1_65 : Calc.port (curve true 2303334252019669452980224 213687083349851445919744) left1_65 = true := by decide +kernel
theorem hleft1_66 : Calc.port (curve true 2730708418719372344819712 213687083349851445919744) left1_66 = true := by decide +kernel
theorem hleft1_67 : Calc.port (curve true 3158082585419075236659200 213687083349851445919744) left1_67 = true := by decide +kernel
theorem hleft1_128 : Calc.port (curve true 1769116543645040838180864 106843541674925722959872) left1_128 = true := by decide +kernel
theorem hleft1_129 : Calc.port (curve true 1982803626994892284100608 106843541674925722959872) left1_129 = true := by decide +kernel
theorem hleft1_130 : Calc.port (curve true 2196490710344743730020352 106843541674925722959872) left1_130 = true := by decide +kernel

end Layer
