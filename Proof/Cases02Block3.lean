-- SPDX-License-Identifier: Apache-2.0
import Proof.Cases02Block1
set_option maxHeartbeats 0
set_option maxRecDepth 18000
set_option Elab.async false
namespace Layer
open LocalPoly Token

theorem cgate02_6_33 : score shape02 line0 left1_6 right1_33 = true := by decide +kernel
theorem cgate02_7_32 : score shape02 line0 left1_7 right1_32 = true := by decide +kernel
theorem cgate02_7_33 : score shape02 line0 left1_7 right1_33 = true := by decide +kernel
theorem cgate02_12_34 : score shape02 line0 left1_12 right1_34 = true := by decide +kernel
theorem cgate02_12_35 : score shape02 line0 left1_12 right1_35 = true := by decide +kernel
theorem cgate02_13_34 : score shape02 line0 left1_13 right1_34 = true := by decide +kernel
theorem cgate02_13_35 : score shape02 line0 left1_13 right1_35 = true := by decide +kernel
theorem cgate02_7_34 : score shape02 line0 left1_7 right1_34 = true := by decide +kernel
theorem cgate02_7_35 : score shape02 line0 left1_7 right1_35 = true := by decide +kernel
theorem cgate02_6_9 : score shape02 line0 left1_6 right1_9 = true := by decide +kernel
theorem cgate02_7_9 : score shape02 line0 left1_7 right1_9 = true := by decide +kernel
theorem cgate02_6_5 : score shape02 line0 left1_6 right1_5 = true := by decide +kernel
theorem cgate02_7_5 : score shape02 line0 left1_7 right1_5 = true := by decide +kernel
theorem cgate02_6_3 : score shape02 line0 left1_6 right1_3 = true := by decide +kernel
theorem cgate02_7_3 : score shape02 line0 left1_7 right1_3 = true := by decide +kernel

end Layer
