-- SPDX-License-Identifier: Apache-2.0
import Proof.Partitions
set_option maxHeartbeats 0
set_option maxRecDepth 18000
set_option Elab.async false
namespace Layer
open Token LocalPoly

theorem hright0_32 : Calc.star (curve false 14167099448608935641088 14167099448608935641088) right0_32 = true := by decide +kernel
theorem hright0_33 : Calc.star (curve false 42501298345826806923264 14167099448608935641088) right0_33 = true := by decide +kernel
theorem hright0_34 : Calc.star (curve false 70835497243044678205440 14167099448608935641088) right0_34 = true := by decide +kernel
theorem hright0_35 : Calc.star (curve false 99169696140262549487616 14167099448608935641088) right0_35 = true := by decide +kernel
theorem hright0_36 : Calc.star (curve false 127503895037480420769792 14167099448608935641088) right0_36 = true := by decide +kernel
theorem hright0_37 : Calc.star (curve false 155838093934698292051968 14167099448608935641088) right0_37 = true := by decide +kernel
theorem hright0_38 : Calc.star (curve false 184172292831916163334144 14167099448608935641088) right0_38 = true := by decide +kernel
theorem hright0_39 : Calc.star (curve false 212506491729134034616320 14167099448608935641088) right0_39 = true := by decide +kernel
theorem hright0_40 : Calc.star (curve false 240840690626351905898496 14167099448608935641088) right0_40 = true := by decide +kernel
theorem hright0_64 : Calc.star (curve false 7083549724304467820544 7083549724304467820544) right0_64 = true := by decide +kernel
theorem hright0_65 : Calc.star (curve false 21250649172913403461632 7083549724304467820544) right0_65 = true := by decide +kernel
theorem hright0_66 : Calc.star (curve false 35417748621522339102720 7083549724304467820544) right0_66 = true := by decide +kernel

end Layer
