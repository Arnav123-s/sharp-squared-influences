-- SPDX-License-Identifier: Apache-2.0
import Proof.Partitions
set_option maxHeartbeats 0
set_option maxRecDepth 18000
namespace Layer
open Token LocalPoly

noncomputable def shape02 : Token.Format := ⟨624,true,16,16,12,true⟩
set_option Elab.async false

theorem cgate02_64_64 : score shape02 line0 left1_64 right1_64 = true := by decide +kernel
theorem cgate02_129_65 : score shape02 line0 left1_129 right1_65 = true := by decide +kernel
theorem cgate02_65_64 : score shape02 line0 left1_65 right1_64 = true := by decide +kernel
theorem cgate02_65_65 : score shape02 line0 left1_65 right1_65 = true := by decide +kernel
theorem cgate02_65_66 : score shape02 line0 left1_65 right1_66 = true := by decide +kernel
theorem cgate02_33_64 : score shape02 line0 left1_33 right1_64 = true := by decide +kernel
theorem cgate02_33_65 : score shape02 line0 left1_33 right1_65 = true := by decide +kernel
theorem cgate02_66_33 : score shape02 line0 left1_66 right1_33 = true := by decide +kernel
theorem cgate02_67_33 : score shape02 line0 left1_67 right1_33 = true := by decide +kernel
theorem cgate02_67_34 : score shape02 line0 left1_67 right1_34 = true := by decide +kernel
theorem cgate02_34_64 : score shape02 line0 left1_34 right1_64 = true := by decide +kernel
theorem cgate02_34_65 : score shape02 line0 left1_34 right1_65 = true := by decide +kernel
theorem cgate02_35_32 : score shape02 line0 left1_35 right1_32 = true := by decide +kernel
theorem cgate02_34_33 : score shape02 line0 left1_34 right1_33 = true := by decide +kernel
theorem cgate02_35_33 : score shape02 line0 left1_35 right1_33 = true := by decide +kernel
theorem cgate02_34_34 : score shape02 line0 left1_34 right1_34 = true := by decide +kernel
theorem cgate02_34_35 : score shape02 line0 left1_34 right1_35 = true := by decide +kernel
theorem cgate02_35_34 : score shape02 line0 left1_35 right1_34 = true := by decide +kernel
theorem cgate02_35_35 : score shape02 line0 left1_35 right1_35 = true := by decide +kernel
theorem cgate02_35_36 : score shape02 line0 left1_35 right1_36 = true := by decide +kernel
theorem cgate02_36_64 : score shape02 line0 left1_36 right1_64 = true := by decide +kernel
theorem cgate02_37_64 : score shape02 line0 left1_37 right1_64 = true := by decide +kernel
theorem cgate02_36_65 : score shape02 line0 left1_36 right1_65 = true := by decide +kernel
theorem cgate02_37_65 : score shape02 line0 left1_37 right1_65 = true := by decide +kernel
theorem cgate02_19_32 : score shape02 line0 left1_19 right1_32 = true := by decide +kernel
theorem cgate02_36_33 : score shape02 line0 left1_36 right1_33 = true := by decide +kernel

end Layer
