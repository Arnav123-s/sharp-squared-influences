-- SPDX-License-Identifier: Apache-2.0
import Proof.Cases11Block1
set_option maxHeartbeats 0
set_option maxRecDepth 18000
set_option Elab.async false
namespace Layer
open LocalPoly Token

theorem cgate11_18_7 : score shape11 line1 left1_18 right0_7 = true := by decide +kernel
theorem cgate11_19_3 : score shape11 line1 left1_19 right0_3 = true := by decide +kernel
theorem cgate11_5_2 : score shape11 line1 left1_5 right0_2 = true := by decide +kernel
theorem cgate11_5_3 : score shape11 line1 left1_5 right0_3 = true := by decide +kernel
theorem cgate11_6_2 : score shape11 line1 left1_6 right0_2 = true := by decide +kernel
theorem cgate11_6_3 : score shape11 line1 left1_6 right0_3 = true := by decide +kernel
theorem cgate11_7_2 : score shape11 line1 left1_7 right0_2 = true := by decide +kernel
theorem cgate11_7_3 : score shape11 line1 left1_7 right0_3 = true := by decide +kernel

end Layer
