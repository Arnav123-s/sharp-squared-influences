-- SPDX-License-Identifier: Apache-2.0
import Proof.Partitions
set_option maxHeartbeats 0
set_option maxRecDepth 18000
set_option Elab.async false
namespace Layer
open Token LocalPoly

theorem hright1_34 : Calc.star (curve true 3799143835468629574418432 427374166699702891839488) right1_34 = true := by decide +kernel
theorem hright1_35 : Calc.star (curve true 4653892168868035358097408 427374166699702891839488) right1_35 = true := by decide +kernel
theorem hright1_36 : Calc.star (curve true 5508640502267441141776384 427374166699702891839488) right1_36 = true := by decide +kernel
theorem hright1_64 : Calc.star (curve true 1875960085319966561140736 213687083349851445919744) right1_64 = true := by decide +kernel
theorem hright1_65 : Calc.star (curve true 2303334252019669452980224 213687083349851445919744) right1_65 = true := by decide +kernel
theorem hright1_66 : Calc.star (curve true 2730708418719372344819712 213687083349851445919744) right1_66 = true := by decide +kernel

end Layer
