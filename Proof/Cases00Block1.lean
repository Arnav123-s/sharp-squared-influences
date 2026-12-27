-- SPDX-License-Identifier: Apache-2.0
import Proof.Partitions
set_option maxHeartbeats 0
set_option maxRecDepth 18000
namespace Layer
open Token LocalPoly

noncomputable def shape00 : Token.Format := ⟨496,true,16,16,13,false⟩
set_option Elab.async false

theorem cgate00_32_32 : score shape00 line0 left0_32 right0_32 = true := by decide +kernel
theorem cgate00_32_33 : score shape00 line0 left0_32 right0_33 = true := by decide +kernel
theorem cgate00_33_32 : score shape00 line0 left0_33 right0_32 = true := by decide +kernel
theorem cgate00_33_33 : score shape00 line0 left0_33 right0_33 = true := by decide +kernel
theorem cgate00_33_34 : score shape00 line0 left0_33 right0_34 = true := by decide +kernel
theorem cgate00_17_32 : score shape00 line0 left0_17 right0_32 = true := by decide +kernel
theorem cgate00_17_33 : score shape00 line0 left0_17 right0_33 = true := by decide +kernel
theorem cgate00_34_34 : score shape00 line0 left0_34 right0_34 = true := by decide +kernel
theorem cgate00_34_35 : score shape00 line0 left0_34 right0_35 = true := by decide +kernel
theorem cgate00_35_17 : score shape00 line0 left0_35 right0_17 = true := by decide +kernel
theorem cgate00_35_36 : score shape00 line0 left0_35 right0_36 = true := by decide +kernel
theorem cgate00_18_32 : score shape00 line0 left0_18 right0_32 = true := by decide +kernel
theorem cgate00_18_33 : score shape00 line0 left0_18 right0_33 = true := by decide +kernel
theorem cgate00_19_16 : score shape00 line0 left0_19 right0_16 = true := by decide +kernel
theorem cgate00_18_34 : score shape00 line0 left0_18 right0_34 = true := by decide +kernel
theorem cgate00_18_35 : score shape00 line0 left0_18 right0_35 = true := by decide +kernel
theorem cgate00_19_17 : score shape00 line0 left0_19 right0_17 = true := by decide +kernel
theorem cgate00_36_18 : score shape00 line0 left0_36 right0_18 = true := by decide +kernel
theorem cgate00_37_18 : score shape00 line0 left0_37 right0_18 = true := by decide +kernel
theorem cgate00_37_19 : score shape00 line0 left0_37 right0_19 = true := by decide +kernel
theorem cgate00_19_18 : score shape00 line0 left0_19 right0_18 = true := by decide +kernel
theorem cgate00_19_19 : score shape00 line0 left0_19 right0_19 = true := by decide +kernel
theorem cgate00_39_20 : score shape00 line0 left0_39 right0_20 = true := by decide +kernel
theorem cgate00_20_16 : score shape00 line0 left0_20 right0_16 = true := by decide +kernel
theorem cgate00_21_16 : score shape00 line0 left0_21 right0_16 = true := by decide +kernel
theorem cgate00_20_17 : score shape00 line0 left0_20 right0_17 = true := by decide +kernel

end Layer
