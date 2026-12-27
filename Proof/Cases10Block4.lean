-- SPDX-License-Identifier: Apache-2.0
import Proof.Cases10Block1
set_option maxHeartbeats 0
set_option maxRecDepth 18000
set_option Elab.async false
namespace Layer
open LocalPoly Token

theorem cgate10_23_24 : score shape10 line1 left0_23 right0_24 = true := by decide +kernel
theorem cgate10_12_8 : score shape10 line1 left0_12 right0_8 = true := by decide +kernel
theorem cgate10_13_8 : score shape10 line1 left0_13 right0_8 = true := by decide +kernel
theorem cgate10_12_9 : score shape10 line1 left0_12 right0_9 = true := by decide +kernel
theorem cgate10_13_9 : score shape10 line1 left0_13 right0_9 = true := by decide +kernel
theorem cgate10_14_8 : score shape10 line1 left0_14 right0_8 = true := by decide +kernel
theorem cgate10_15_8 : score shape10 line1 left0_15 right0_8 = true := by decide +kernel
theorem cgate10_14_9 : score shape10 line1 left0_14 right0_9 = true := by decide +kernel
theorem cgate10_15_9 : score shape10 line1 left0_15 right0_9 = true := by decide +kernel
theorem cgate10_12_10 : score shape10 line1 left0_12 right0_10 = true := by decide +kernel
theorem cgate10_13_10 : score shape10 line1 left0_13 right0_10 = true := by decide +kernel
theorem cgate10_12_22 : score shape10 line1 left0_12 right0_22 = true := by decide +kernel
theorem cgate10_12_23 : score shape10 line1 left0_12 right0_23 = true := by decide +kernel
theorem cgate10_13_11 : score shape10 line1 left0_13 right0_11 = true := by decide +kernel
theorem cgate10_14_10 : score shape10 line1 left0_14 right0_10 = true := by decide +kernel
theorem cgate10_15_10 : score shape10 line1 left0_15 right0_10 = true := by decide +kernel
theorem cgate10_14_11 : score shape10 line1 left0_14 right0_11 = true := by decide +kernel
theorem cgate10_15_11 : score shape10 line1 left0_15 right0_11 = true := by decide +kernel
theorem cgate10_24_12 : score shape10 line1 left0_24 right0_12 = true := by decide +kernel
theorem cgate10_25_12 : score shape10 line1 left0_25 right0_12 = true := by decide +kernel
theorem cgate10_25_13 : score shape10 line1 left0_25 right0_13 = true := by decide +kernel
theorem cgate10_13_12 : score shape10 line1 left0_13 right0_12 = true := by decide +kernel
theorem cgate10_13_13 : score shape10 line1 left0_13 right0_13 = true := by decide +kernel
theorem cgate10_27_14 : score shape10 line1 left0_27 right0_14 = true := by decide +kernel
theorem cgate10_14_12 : score shape10 line1 left0_14 right0_12 = true := by decide +kernel
theorem cgate10_15_12 : score shape10 line1 left0_15 right0_12 = true := by decide +kernel

end Layer
