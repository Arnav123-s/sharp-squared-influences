-- SPDX-License-Identifier: Apache-2.0
import Proof.Cases10Block1
set_option maxHeartbeats 0
set_option maxRecDepth 18000
set_option Elab.async false
namespace Layer
open LocalPoly Token

theorem cgate10_14_13 : score shape10 line1 left0_14 right0_13 = true := by decide +kernel
theorem cgate10_15_13 : score shape10 line1 left0_15 right0_13 = true := by decide +kernel
theorem cgate10_14_14 : score shape10 line1 left0_14 right0_14 = true := by decide +kernel
theorem cgate10_29_15 : score shape10 line1 left0_29 right0_15 = true := by decide +kernel
theorem cgate10_15_14 : score shape10 line1 left0_15 right0_14 = true := by decide +kernel
theorem cgate10_15_15 : score shape10 line1 left0_15 right0_15 = true := by decide +kernel

end Layer
