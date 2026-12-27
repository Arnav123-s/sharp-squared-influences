-- SPDX-License-Identifier: Apache-2.0
import Proof.Partitions
set_option maxHeartbeats 0
set_option maxRecDepth 18000
set_option Elab.async false
namespace Layer
open Token LocalPoly

theorem hleft1_131 : Calc.port (curve true 2410177793694595175940096 106843541674925722959872) left1_131 = true := by decide +kernel
theorem hright0_2 : Calc.star (curve false 226673591177742970257408 226673591177742970257408) right0_2 = true := by decide +kernel
theorem hright0_3 : Calc.star (curve false 680020773533228910772224 226673591177742970257408) right0_3 = true := by decide +kernel
theorem hright0_4 : Calc.star (curve false 113336795588871485128704 113336795588871485128704) right0_4 = true := by decide +kernel
theorem hright0_5 : Calc.star (curve false 340010386766614455386112 113336795588871485128704) right0_5 = true := by decide +kernel
theorem hright0_6 : Calc.star (curve false 566683977944357425643520 113336795588871485128704) right0_6 = true := by decide +kernel
theorem hright0_7 : Calc.star (curve false 793357569122100395900928 113336795588871485128704) right0_7 = true := by decide +kernel
theorem hright0_8 : Calc.star (curve false 56668397794435742564352 56668397794435742564352) right0_8 = true := by decide +kernel
theorem hright0_9 : Calc.star (curve false 170005193383307227693056 56668397794435742564352) right0_9 = true := by decide +kernel
theorem hright0_10 : Calc.star (curve false 283341988972178712821760 56668397794435742564352) right0_10 = true := by decide +kernel
theorem hright0_11 : Calc.star (curve false 396678784561050197950464 56668397794435742564352) right0_11 = true := by decide +kernel
theorem hright0_12 : Calc.star (curve false 510015580149921683079168 56668397794435742564352) right0_12 = true := by decide +kernel

end Layer
