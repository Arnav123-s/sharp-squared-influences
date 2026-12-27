-- SPDX-License-Identifier: Apache-2.0
import Proof.Partitions
set_option maxHeartbeats 0
set_option maxRecDepth 18000
namespace Layer
open Token LocalPoly

noncomputable def shape22 : Token.Format := ⟨592,false,14,16,12,true⟩
set_option Elab.async false

theorem cgate22_64_64 : score shape22 line2 left1_64 right1_64 = true := by decide +kernel
theorem cgate22_64_65 : score shape22 line2 left1_64 right1_65 = true := by decide +kernel
theorem cgate22_65_64 : score shape22 line2 left1_65 right1_64 = true := by decide +kernel
theorem cgate22_65_65 : score shape22 line2 left1_65 right1_65 = true := by decide +kernel
theorem cgate22_65_33 : score shape22 line2 left1_65 right1_33 = true := by decide +kernel
theorem cgate22_33_64 : score shape22 line2 left1_33 right1_64 = true := by decide +kernel
theorem cgate22_33_65 : score shape22 line2 left1_33 right1_65 = true := by decide +kernel
theorem cgate22_33_33 : score shape22 line2 left1_33 right1_33 = true := by decide +kernel
theorem cgate22_33_34 : score shape22 line2 left1_33 right1_34 = true := by decide +kernel
theorem cgate22_34_32 : score shape22 line2 left1_34 right1_32 = true := by decide +kernel
theorem cgate22_35_32 : score shape22 line2 left1_35 right1_32 = true := by decide +kernel
theorem cgate22_34_33 : score shape22 line2 left1_34 right1_33 = true := by decide +kernel
theorem cgate22_35_33 : score shape22 line2 left1_35 right1_33 = true := by decide +kernel
theorem cgate22_34_34 : score shape22 line2 left1_34 right1_34 = true := by decide +kernel
theorem cgate22_34_35 : score shape22 line2 left1_34 right1_35 = true := by decide +kernel
theorem cgate22_35_34 : score shape22 line2 left1_35 right1_34 = true := by decide +kernel
theorem cgate22_35_35 : score shape22 line2 left1_35 right1_35 = true := by decide +kernel
theorem cgate22_35_18 : score shape22 line2 left1_35 right1_18 = true := by decide +kernel
theorem cgate22_18_32 : score shape22 line2 left1_18 right1_32 = true := by decide +kernel
theorem cgate22_19_32 : score shape22 line2 left1_19 right1_32 = true := by decide +kernel
theorem cgate22_9_33 : score shape22 line2 left1_9 right1_33 = true := by decide +kernel
theorem cgate22_18_34 : score shape22 line2 left1_18 right1_34 = true := by decide +kernel
theorem cgate22_18_35 : score shape22 line2 left1_18 right1_35 = true := by decide +kernel
theorem cgate22_19_34 : score shape22 line2 left1_19 right1_34 = true := by decide +kernel
theorem cgate22_19_35 : score shape22 line2 left1_19 right1_35 = true := by decide +kernel
theorem cgate22_18_18 : score shape22 line2 left1_18 right1_18 = true := by decide +kernel

end Layer
