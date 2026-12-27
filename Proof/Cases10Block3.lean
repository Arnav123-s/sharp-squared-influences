-- SPDX-License-Identifier: Apache-2.0
import Proof.Cases10Block1
set_option maxHeartbeats 0
set_option maxRecDepth 18000
set_option Elab.async false
namespace Layer
open LocalPoly Token

theorem cgate10_20_16 : score shape10 line1 left0_20 right0_16 = true := by decide +kernel
theorem cgate10_21_16 : score shape10 line1 left0_21 right0_16 = true := by decide +kernel
theorem cgate10_20_17 : score shape10 line1 left0_20 right0_17 = true := by decide +kernel
theorem cgate10_21_17 : score shape10 line1 left0_21 right0_17 = true := by decide +kernel
theorem cgate10_11_16 : score shape10 line1 left0_11 right0_16 = true := by decide +kernel
theorem cgate10_11_17 : score shape10 line1 left0_11 right0_17 = true := by decide +kernel
theorem cgate10_20_18 : score shape10 line1 left0_20 right0_18 = true := by decide +kernel
theorem cgate10_21_18 : score shape10 line1 left0_21 right0_18 = true := by decide +kernel
theorem cgate10_20_19 : score shape10 line1 left0_20 right0_19 = true := by decide +kernel
theorem cgate10_21_19 : score shape10 line1 left0_21 right0_19 = true := by decide +kernel
theorem cgate10_11_18 : score shape10 line1 left0_11 right0_18 = true := by decide +kernel
theorem cgate10_22_19 : score shape10 line1 left0_22 right0_19 = true := by decide +kernel
theorem cgate10_23_19 : score shape10 line1 left0_23 right0_19 = true := by decide +kernel
theorem cgate10_40_20 : score shape10 line1 left0_40 right0_20 = true := by decide +kernel
theorem cgate10_41_20 : score shape10 line1 left0_41 right0_20 = true := by decide +kernel
theorem cgate10_41_21 : score shape10 line1 left0_41 right0_21 = true := by decide +kernel
theorem cgate10_21_20 : score shape10 line1 left0_21 right0_20 = true := by decide +kernel
theorem cgate10_21_21 : score shape10 line1 left0_21 right0_21 = true := by decide +kernel
theorem cgate10_21_22 : score shape10 line1 left0_21 right0_22 = true := by decide +kernel
theorem cgate10_22_20 : score shape10 line1 left0_22 right0_20 = true := by decide +kernel
theorem cgate10_23_20 : score shape10 line1 left0_23 right0_20 = true := by decide +kernel
theorem cgate10_22_21 : score shape10 line1 left0_22 right0_21 = true := by decide +kernel
theorem cgate10_23_21 : score shape10 line1 left0_23 right0_21 = true := by decide +kernel
theorem cgate10_22_22 : score shape10 line1 left0_22 right0_22 = true := by decide +kernel
theorem cgate10_22_23 : score shape10 line1 left0_22 right0_23 = true := by decide +kernel
theorem cgate10_23_11 : score shape10 line1 left0_23 right0_11 = true := by decide +kernel

end Layer
