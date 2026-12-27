-- SPDX-License-Identifier: Apache-2.0
import Proof.Partitions
set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 18000
namespace Layer
open Token LocalPoly

noncomputable def shape21 : Token.Format := ⟨576,false,14,16,13,false⟩
theorem cgate21_64_4 : score shape21 line2 left1_64 right0_4 = true := by decide +kernel
theorem cgate21_65_4 : score shape21 line2 left1_65 right0_4 = true := by decide +kernel
theorem cgate21_64_5 : score shape21 line2 left1_64 right0_5 = true := by decide +kernel
theorem cgate21_65_5 : score shape21 line2 left1_65 right0_5 = true := by decide +kernel
theorem cgate21_33_2 : score shape21 line2 left1_33 right0_2 = true := by decide +kernel
theorem cgate21_64_6 : score shape21 line2 left1_64 right0_6 = true := by decide +kernel
theorem cgate21_128_14 : score shape21 line2 left1_128 right0_14 = true := by decide +kernel
theorem cgate21_128_15 : score shape21 line2 left1_128 right0_15 = true := by decide +kernel
theorem cgate21_129_7 : score shape21 line2 left1_129 right0_7 = true := by decide +kernel
theorem cgate21_65_6 : score shape21 line2 left1_65 right0_6 = true := by decide +kernel
theorem cgate21_65_7 : score shape21 line2 left1_65 right0_7 = true := by decide +kernel
theorem cgate21_33_6 : score shape21 line2 left1_33 right0_6 = true := by decide +kernel
theorem cgate21_33_7 : score shape21 line2 left1_33 right0_7 = true := by decide +kernel
theorem cgate21_34_4 : score shape21 line2 left1_34 right0_4 = true := by decide +kernel
theorem cgate21_35_4 : score shape21 line2 left1_35 right0_4 = true := by decide +kernel
theorem cgate21_34_5 : score shape21 line2 left1_34 right0_5 = true := by decide +kernel
theorem cgate21_35_5 : score shape21 line2 left1_35 right0_5 = true := by decide +kernel
theorem cgate21_34_6 : score shape21 line2 left1_34 right0_6 = true := by decide +kernel
theorem cgate21_34_7 : score shape21 line2 left1_34 right0_7 = true := by decide +kernel
theorem cgate21_35_6 : score shape21 line2 left1_35 right0_6 = true := by decide +kernel
theorem cgate21_35_7 : score shape21 line2 left1_35 right0_7 = true := by decide +kernel
theorem cgate21_9_2 : score shape21 line2 left1_9 right0_2 = true := by decide +kernel
theorem cgate21_18_6 : score shape21 line2 left1_18 right0_6 = true := by decide +kernel
theorem cgate21_18_7 : score shape21 line2 left1_18 right0_7 = true := by decide +kernel
theorem cgate21_19_3 : score shape21 line2 left1_19 right0_3 = true := by decide +kernel
theorem cgate21_5_2 : score shape21 line2 left1_5 right0_2 = true := by decide +kernel
theorem cgate21_5_3 : score shape21 line2 left1_5 right0_3 = true := by decide +kernel
theorem cgate21_6_2 : score shape21 line2 left1_6 right0_2 = true := by decide +kernel
theorem cgate21_6_3 : score shape21 line2 left1_6 right0_3 = true := by decide +kernel
theorem cgate21_7_2 : score shape21 line2 left1_7 right0_2 = true := by decide +kernel
theorem cgate21_7_3 : score shape21 line2 left1_7 right0_3 = true := by decide +kernel

end Layer
