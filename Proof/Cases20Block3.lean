-- SPDX-License-Identifier: Apache-2.0
import Proof.Cases20Block1
set_option maxHeartbeats 0
set_option maxRecDepth 18000
set_option Elab.async false
namespace Layer
open LocalPoly Token

theorem cgate20_13_12 : score shape20 line2 left0_13 right0_12 = true := by decide +kernel
theorem cgate20_13_13 : score shape20 line2 left0_13 right0_13 = true := by decide +kernel
theorem cgate20_27_14 : score shape20 line2 left0_27 right0_14 = true := by decide +kernel
theorem cgate20_14_12 : score shape20 line2 left0_14 right0_12 = true := by decide +kernel
theorem cgate20_15_12 : score shape20 line2 left0_15 right0_12 = true := by decide +kernel
theorem cgate20_14_13 : score shape20 line2 left0_14 right0_13 = true := by decide +kernel
theorem cgate20_15_13 : score shape20 line2 left0_15 right0_13 = true := by decide +kernel
theorem cgate20_14_14 : score shape20 line2 left0_14 right0_14 = true := by decide +kernel
theorem cgate20_29_15 : score shape20 line2 left0_29 right0_15 = true := by decide +kernel
theorem cgate20_15_14 : score shape20 line2 left0_15 right0_14 = true := by decide +kernel
theorem cgate20_15_15 : score shape20 line2 left0_15 right0_15 = true := by decide +kernel

end Layer
