-- SPDX-License-Identifier: Apache-2.0
import Proof.Partitions
set_option maxHeartbeats 0
set_option maxRecDepth 18000
namespace Layer
open Token LocalPoly

noncomputable def shape11 : Token.Format := ⟨592,true,16,16,13,false⟩
set_option Elab.async false

theorem cgate11_64_4 : score shape11 line1 left1_64 right0_4 = true := by decide +kernel
theorem cgate11_65_4 : score shape11 line1 left1_65 right0_4 = true := by decide +kernel
theorem cgate11_64_5 : score shape11 line1 left1_64 right0_5 = true := by decide +kernel
theorem cgate11_65_5 : score shape11 line1 left1_65 right0_5 = true := by decide +kernel
theorem cgate11_33_2 : score shape11 line1 left1_33 right0_2 = true := by decide +kernel
theorem cgate11_64_6 : score shape11 line1 left1_64 right0_6 = true := by decide +kernel
theorem cgate11_128_14 : score shape11 line1 left1_128 right0_14 = true := by decide +kernel
theorem cgate11_128_15 : score shape11 line1 left1_128 right0_15 = true := by decide +kernel
theorem cgate11_129_14 : score shape11 line1 left1_129 right0_14 = true := by decide +kernel
theorem cgate11_129_15 : score shape11 line1 left1_129 right0_15 = true := by decide +kernel
theorem cgate11_65_6 : score shape11 line1 left1_65 right0_6 = true := by decide +kernel
theorem cgate11_65_7 : score shape11 line1 left1_65 right0_7 = true := by decide +kernel
theorem cgate11_33_6 : score shape11 line1 left1_33 right0_6 = true := by decide +kernel
theorem cgate11_66_7 : score shape11 line1 left1_66 right0_7 = true := by decide +kernel
theorem cgate11_67_7 : score shape11 line1 left1_67 right0_7 = true := by decide +kernel
theorem cgate11_34_4 : score shape11 line1 left1_34 right0_4 = true := by decide +kernel
theorem cgate11_35_4 : score shape11 line1 left1_35 right0_4 = true := by decide +kernel
theorem cgate11_34_5 : score shape11 line1 left1_34 right0_5 = true := by decide +kernel
theorem cgate11_35_5 : score shape11 line1 left1_35 right0_5 = true := by decide +kernel
theorem cgate11_34_6 : score shape11 line1 left1_34 right0_6 = true := by decide +kernel
theorem cgate11_34_7 : score shape11 line1 left1_34 right0_7 = true := by decide +kernel
theorem cgate11_35_6 : score shape11 line1 left1_35 right0_6 = true := by decide +kernel
theorem cgate11_35_7 : score shape11 line1 left1_35 right0_7 = true := by decide +kernel
theorem cgate11_18_2 : score shape11 line1 left1_18 right0_2 = true := by decide +kernel
theorem cgate11_19_2 : score shape11 line1 left1_19 right0_2 = true := by decide +kernel
theorem cgate11_18_6 : score shape11 line1 left1_18 right0_6 = true := by decide +kernel

end Layer
