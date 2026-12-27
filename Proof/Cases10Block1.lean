-- SPDX-License-Identifier: Apache-2.0
import Proof.Partitions
set_option maxHeartbeats 0
set_option maxRecDepth 18000
namespace Layer
open Token LocalPoly

noncomputable def shape10 : Token.Format := ⟨496,true,16,16,13,false⟩
set_option Elab.async false

theorem cgate10_64_64 : score shape10 line1 left0_64 right0_64 = true := by decide +kernel
theorem cgate10_64_65 : score shape10 line1 left0_64 right0_65 = true := by decide +kernel
theorem cgate10_65_64 : score shape10 line1 left0_65 right0_64 = true := by decide +kernel
theorem cgate10_65_65 : score shape10 line1 left0_65 right0_65 = true := by decide +kernel
theorem cgate10_65_66 : score shape10 line1 left0_65 right0_66 = true := by decide +kernel
theorem cgate10_66_64 : score shape10 line1 left0_66 right0_64 = true := by decide +kernel
theorem cgate10_67_64 : score shape10 line1 left0_67 right0_64 = true := by decide +kernel
theorem cgate10_66_65 : score shape10 line1 left0_66 right0_65 = true := by decide +kernel
theorem cgate10_67_65 : score shape10 line1 left0_67 right0_65 = true := by decide +kernel
theorem cgate10_66_66 : score shape10 line1 left0_66 right0_66 = true := by decide +kernel
theorem cgate10_66_67 : score shape10 line1 left0_66 right0_67 = true := by decide +kernel
theorem cgate10_67_66 : score shape10 line1 left0_67 right0_66 = true := by decide +kernel
theorem cgate10_67_67 : score shape10 line1 left0_67 right0_67 = true := by decide +kernel
theorem cgate10_67_68 : score shape10 line1 left0_67 right0_68 = true := by decide +kernel
theorem cgate10_34_64 : score shape10 line1 left0_34 right0_64 = true := by decide +kernel
theorem cgate10_34_65 : score shape10 line1 left0_34 right0_65 = true := by decide +kernel
theorem cgate10_35_32 : score shape10 line1 left0_35 right0_32 = true := by decide +kernel
theorem cgate10_34_66 : score shape10 line1 left0_34 right0_66 = true := by decide +kernel
theorem cgate10_34_67 : score shape10 line1 left0_34 right0_67 = true := by decide +kernel
theorem cgate10_35_33 : score shape10 line1 left0_35 right0_33 = true := by decide +kernel
theorem cgate10_68_68 : score shape10 line1 left0_68 right0_68 = true := by decide +kernel
theorem cgate10_68_69 : score shape10 line1 left0_68 right0_69 = true := by decide +kernel
theorem cgate10_69_34 : score shape10 line1 left0_69 right0_34 = true := by decide +kernel
theorem cgate10_69_70 : score shape10 line1 left0_69 right0_70 = true := by decide +kernel
theorem cgate10_35_68 : score shape10 line1 left0_35 right0_68 = true := by decide +kernel
theorem cgate10_35_69 : score shape10 line1 left0_35 right0_69 = true := by decide +kernel

end Layer
