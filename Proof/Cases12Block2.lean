-- SPDX-License-Identifier: Apache-2.0
import Proof.Cases12Block1
set_option maxHeartbeats 0
set_option maxRecDepth 18000
set_option Elab.async false
namespace Layer
open LocalPoly Token

theorem cgate12_36_18 : score shape12 line1 left1_36 right1_18 = true := by decide +kernel
theorem cgate12_37_18 : score shape12 line1 left1_37 right1_18 = true := by decide +kernel
theorem cgate12_18_19 : score shape12 line1 left1_18 right1_19 = true := by decide +kernel
theorem cgate12_19_9 : score shape12 line1 left1_19 right1_9 = true := by decide +kernel
theorem cgate12_9_10 : score shape12 line1 left1_9 right1_10 = true := by decide +kernel
theorem cgate12_10_32 : score shape12 line1 left1_10 right1_32 = true := by decide +kernel
theorem cgate12_10_33 : score shape12 line1 left1_10 right1_33 = true := by decide +kernel
theorem cgate12_11_32 : score shape12 line1 left1_11 right1_32 = true := by decide +kernel
theorem cgate12_11_33 : score shape12 line1 left1_11 right1_33 = true := by decide +kernel
theorem cgate12_10_34 : score shape12 line1 left1_10 right1_34 = true := by decide +kernel
theorem cgate12_10_35 : score shape12 line1 left1_10 right1_35 = true := by decide +kernel
theorem cgate12_11_34 : score shape12 line1 left1_11 right1_34 = true := by decide +kernel
theorem cgate12_11_35 : score shape12 line1 left1_11 right1_35 = true := by decide +kernel
theorem cgate12_5_9 : score shape12 line1 left1_5 right1_9 = true := by decide +kernel
theorem cgate12_5_5 : score shape12 line1 left1_5 right1_5 = true := by decide +kernel
theorem cgate12_5_3 : score shape12 line1 left1_5 right1_3 = true := by decide +kernel
theorem cgate12_6_32 : score shape12 line1 left1_6 right1_32 = true := by decide +kernel
theorem cgate12_6_33 : score shape12 line1 left1_6 right1_33 = true := by decide +kernel
theorem cgate12_7_32 : score shape12 line1 left1_7 right1_32 = true := by decide +kernel
theorem cgate12_7_33 : score shape12 line1 left1_7 right1_33 = true := by decide +kernel
theorem cgate12_12_34 : score shape12 line1 left1_12 right1_34 = true := by decide +kernel
theorem cgate12_12_35 : score shape12 line1 left1_12 right1_35 = true := by decide +kernel
theorem cgate12_13_34 : score shape12 line1 left1_13 right1_34 = true := by decide +kernel
theorem cgate12_13_35 : score shape12 line1 left1_13 right1_35 = true := by decide +kernel
theorem cgate12_7_34 : score shape12 line1 left1_7 right1_34 = true := by decide +kernel
theorem cgate12_7_35 : score shape12 line1 left1_7 right1_35 = true := by decide +kernel

end Layer
