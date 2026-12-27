-- SPDX-License-Identifier: Apache-2.0
import Proof.Cases22Block1
set_option maxHeartbeats 0
set_option maxRecDepth 18000
set_option Elab.async false
namespace Layer
open LocalPoly Token

theorem cgate22_18_19 : score shape22 line2 left1_18 right1_19 = true := by decide +kernel
theorem cgate22_19_9 : score shape22 line2 left1_19 right1_9 = true := by decide +kernel
theorem cgate22_9_5 : score shape22 line2 left1_9 right1_5 = true := by decide +kernel
theorem cgate22_10_32 : score shape22 line2 left1_10 right1_32 = true := by decide +kernel
theorem cgate22_10_33 : score shape22 line2 left1_10 right1_33 = true := by decide +kernel
theorem cgate22_11_32 : score shape22 line2 left1_11 right1_32 = true := by decide +kernel
theorem cgate22_11_33 : score shape22 line2 left1_11 right1_33 = true := by decide +kernel
theorem cgate22_10_34 : score shape22 line2 left1_10 right1_34 = true := by decide +kernel
theorem cgate22_10_35 : score shape22 line2 left1_10 right1_35 = true := by decide +kernel
theorem cgate22_11_34 : score shape22 line2 left1_11 right1_34 = true := by decide +kernel
theorem cgate22_11_35 : score shape22 line2 left1_11 right1_35 = true := by decide +kernel
theorem cgate22_5_9 : score shape22 line2 left1_5 right1_9 = true := by decide +kernel
theorem cgate22_5_5 : score shape22 line2 left1_5 right1_5 = true := by decide +kernel
theorem cgate22_5_3 : score shape22 line2 left1_5 right1_3 = true := by decide +kernel
theorem cgate22_6_32 : score shape22 line2 left1_6 right1_32 = true := by decide +kernel
theorem cgate22_6_33 : score shape22 line2 left1_6 right1_33 = true := by decide +kernel
theorem cgate22_7_32 : score shape22 line2 left1_7 right1_32 = true := by decide +kernel
theorem cgate22_7_33 : score shape22 line2 left1_7 right1_33 = true := by decide +kernel
theorem cgate22_12_34 : score shape22 line2 left1_12 right1_34 = true := by decide +kernel
theorem cgate22_12_35 : score shape22 line2 left1_12 right1_35 = true := by decide +kernel
theorem cgate22_13_34 : score shape22 line2 left1_13 right1_34 = true := by decide +kernel
theorem cgate22_13_35 : score shape22 line2 left1_13 right1_35 = true := by decide +kernel
theorem cgate22_7_34 : score shape22 line2 left1_7 right1_34 = true := by decide +kernel
theorem cgate22_7_35 : score shape22 line2 left1_7 right1_35 = true := by decide +kernel
theorem cgate22_3_9 : score shape22 line2 left1_3 right1_9 = true := by decide +kernel
theorem cgate22_3_5 : score shape22 line2 left1_3 right1_5 = true := by decide +kernel

end Layer
