-- SPDX-License-Identifier: Apache-2.0
import Proof.Partitions
set_option maxHeartbeats 0
set_option maxRecDepth 18000
namespace Layer
open Token LocalPoly

noncomputable def shape20 : Token.Format := ⟨464,false,14,16,13,false⟩
set_option Elab.async false

theorem cgate20_16_16 : score shape20 line2 left0_16 right0_16 = true := by decide +kernel
theorem cgate20_33_17 : score shape20 line2 left0_33 right0_17 = true := by decide +kernel
theorem cgate20_17_16 : score shape20 line2 left0_17 right0_16 = true := by decide +kernel
theorem cgate20_17_17 : score shape20 line2 left0_17 right0_17 = true := by decide +kernel
theorem cgate20_35_18 : score shape20 line2 left0_35 right0_18 = true := by decide +kernel
theorem cgate20_18_16 : score shape20 line2 left0_18 right0_16 = true := by decide +kernel
theorem cgate20_19_16 : score shape20 line2 left0_19 right0_16 = true := by decide +kernel
theorem cgate20_18_17 : score shape20 line2 left0_18 right0_17 = true := by decide +kernel
theorem cgate20_19_17 : score shape20 line2 left0_19 right0_17 = true := by decide +kernel
theorem cgate20_18_18 : score shape20 line2 left0_18 right0_18 = true := by decide +kernel
theorem cgate20_37_19 : score shape20 line2 left0_37 right0_19 = true := by decide +kernel
theorem cgate20_19_18 : score shape20 line2 left0_19 right0_18 = true := by decide +kernel
theorem cgate20_19_19 : score shape20 line2 left0_19 right0_19 = true := by decide +kernel
theorem cgate20_39_20 : score shape20 line2 left0_39 right0_20 = true := by decide +kernel
theorem cgate20_10_16 : score shape20 line2 left0_10 right0_16 = true := by decide +kernel
theorem cgate20_10_17 : score shape20 line2 left0_10 right0_17 = true := by decide +kernel
theorem cgate20_11_8 : score shape20 line2 left0_11 right0_8 = true := by decide +kernel
theorem cgate20_20_18 : score shape20 line2 left0_20 right0_18 = true := by decide +kernel
theorem cgate20_21_18 : score shape20 line2 left0_21 right0_18 = true := by decide +kernel
theorem cgate20_20_19 : score shape20 line2 left0_20 right0_19 = true := by decide +kernel
theorem cgate20_21_19 : score shape20 line2 left0_21 right0_19 = true := by decide +kernel
theorem cgate20_11_9 : score shape20 line2 left0_11 right0_9 = true := by decide +kernel
theorem cgate20_20_20 : score shape20 line2 left0_20 right0_20 = true := by decide +kernel
theorem cgate20_20_21 : score shape20 line2 left0_20 right0_21 = true := by decide +kernel
theorem cgate20_21_20 : score shape20 line2 left0_21 right0_20 = true := by decide +kernel
theorem cgate20_21_21 : score shape20 line2 left0_21 right0_21 = true := by decide +kernel

end Layer
