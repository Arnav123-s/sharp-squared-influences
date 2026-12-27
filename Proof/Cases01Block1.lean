-- SPDX-License-Identifier: Apache-2.0
import Proof.Partitions
set_option maxHeartbeats 0
set_option maxRecDepth 18000
namespace Layer
open Token LocalPoly

noncomputable def shape01 : Token.Format := ⟨592,true,16,16,13,false⟩
set_option Elab.async false

theorem cgate01_64_4 : score shape01 line0 left1_64 right0_4 = true := by decide +kernel
theorem cgate01_65_4 : score shape01 line0 left1_65 right0_4 = true := by decide +kernel
theorem cgate01_64_5 : score shape01 line0 left1_64 right0_5 = true := by decide +kernel
theorem cgate01_65_5 : score shape01 line0 left1_65 right0_5 = true := by decide +kernel
theorem cgate01_33_4 : score shape01 line0 left1_33 right0_4 = true := by decide +kernel
theorem cgate01_33_5 : score shape01 line0 left1_33 right0_5 = true := by decide +kernel
theorem cgate01_128_6 : score shape01 line0 left1_128 right0_6 = true := by decide +kernel
theorem cgate01_129_6 : score shape01 line0 left1_129 right0_6 = true := by decide +kernel
theorem cgate01_128_14 : score shape01 line0 left1_128 right0_14 = true := by decide +kernel
theorem cgate01_128_15 : score shape01 line0 left1_128 right0_15 = true := by decide +kernel
theorem cgate01_129_14 : score shape01 line0 left1_129 right0_14 = true := by decide +kernel
theorem cgate01_129_15 : score shape01 line0 left1_129 right0_15 = true := by decide +kernel
theorem cgate01_65_6 : score shape01 line0 left1_65 right0_6 = true := by decide +kernel
theorem cgate01_130_7 : score shape01 line0 left1_130 right0_7 = true := by decide +kernel
theorem cgate01_131_7 : score shape01 line0 left1_131 right0_7 = true := by decide +kernel
theorem cgate01_33_6 : score shape01 line0 left1_33 right0_6 = true := by decide +kernel
theorem cgate01_66_7 : score shape01 line0 left1_66 right0_7 = true := by decide +kernel
theorem cgate01_67_7 : score shape01 line0 left1_67 right0_7 = true := by decide +kernel
theorem cgate01_34_4 : score shape01 line0 left1_34 right0_4 = true := by decide +kernel
theorem cgate01_35_4 : score shape01 line0 left1_35 right0_4 = true := by decide +kernel
theorem cgate01_34_5 : score shape01 line0 left1_34 right0_5 = true := by decide +kernel
theorem cgate01_35_5 : score shape01 line0 left1_35 right0_5 = true := by decide +kernel
theorem cgate01_34_6 : score shape01 line0 left1_34 right0_6 = true := by decide +kernel
theorem cgate01_34_7 : score shape01 line0 left1_34 right0_7 = true := by decide +kernel
theorem cgate01_35_6 : score shape01 line0 left1_35 right0_6 = true := by decide +kernel
theorem cgate01_35_7 : score shape01 line0 left1_35 right0_7 = true := by decide +kernel

end Layer
