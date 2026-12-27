-- SPDX-License-Identifier: Apache-2.0
import Proof.Cases20Block1
set_option maxHeartbeats 0
set_option maxRecDepth 18000
set_option Elab.async false
namespace Layer
open LocalPoly Token

theorem cgate20_21_22 : score shape20 line2 left0_21 right0_22 = true := by decide +kernel
theorem cgate20_11_20 : score shape20 line2 left0_11 right0_20 = true := by decide +kernel
theorem cgate20_11_21 : score shape20 line2 left0_11 right0_21 = true := by decide +kernel
theorem cgate20_22_22 : score shape20 line2 left0_22 right0_22 = true := by decide +kernel
theorem cgate20_22_23 : score shape20 line2 left0_22 right0_23 = true := by decide +kernel
theorem cgate20_23_11 : score shape20 line2 left0_23 right0_11 = true := by decide +kernel
theorem cgate20_23_24 : score shape20 line2 left0_23 right0_24 = true := by decide +kernel
theorem cgate20_12_8 : score shape20 line2 left0_12 right0_8 = true := by decide +kernel
theorem cgate20_13_8 : score shape20 line2 left0_13 right0_8 = true := by decide +kernel
theorem cgate20_12_9 : score shape20 line2 left0_12 right0_9 = true := by decide +kernel
theorem cgate20_13_9 : score shape20 line2 left0_13 right0_9 = true := by decide +kernel
theorem cgate20_14_8 : score shape20 line2 left0_14 right0_8 = true := by decide +kernel
theorem cgate20_15_8 : score shape20 line2 left0_15 right0_8 = true := by decide +kernel
theorem cgate20_14_9 : score shape20 line2 left0_14 right0_9 = true := by decide +kernel
theorem cgate20_15_9 : score shape20 line2 left0_15 right0_9 = true := by decide +kernel
theorem cgate20_12_10 : score shape20 line2 left0_12 right0_10 = true := by decide +kernel
theorem cgate20_13_10 : score shape20 line2 left0_13 right0_10 = true := by decide +kernel
theorem cgate20_12_11 : score shape20 line2 left0_12 right0_11 = true := by decide +kernel
theorem cgate20_13_11 : score shape20 line2 left0_13 right0_11 = true := by decide +kernel
theorem cgate20_14_10 : score shape20 line2 left0_14 right0_10 = true := by decide +kernel
theorem cgate20_15_10 : score shape20 line2 left0_15 right0_10 = true := by decide +kernel
theorem cgate20_14_11 : score shape20 line2 left0_14 right0_11 = true := by decide +kernel
theorem cgate20_15_11 : score shape20 line2 left0_15 right0_11 = true := by decide +kernel
theorem cgate20_24_12 : score shape20 line2 left0_24 right0_12 = true := by decide +kernel
theorem cgate20_25_12 : score shape20 line2 left0_25 right0_12 = true := by decide +kernel
theorem cgate20_25_13 : score shape20 line2 left0_25 right0_13 = true := by decide +kernel

end Layer
