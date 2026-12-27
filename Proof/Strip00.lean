-- SPDX-License-Identifier: Apache-2.0
import Proof.Partitions
set_option maxHeartbeats 0
set_option maxRecDepth 18000
set_option Elab.async false
namespace Layer
open Token LocalPoly

theorem hleft0_10 : Calc.port (curve false 283341988972178712821760 56668397794435742564352) left0_10 = true := by decide +kernel
theorem hleft0_11 : Calc.port (curve false 396678784561050197950464 56668397794435742564352) left0_11 = true := by decide +kernel
theorem hleft0_12 : Calc.port (curve false 510015580149921683079168 56668397794435742564352) left0_12 = true := by decide +kernel
theorem hleft0_13 : Calc.port (curve false 623352375738793168207872 56668397794435742564352) left0_13 = true := by decide +kernel
theorem hleft0_14 : Calc.port (curve false 736689171327664653336576 56668397794435742564352) left0_14 = true := by decide +kernel
theorem hleft0_15 : Calc.port (curve false 850025966916536138465280 56668397794435742564352) left0_15 = true := by decide +kernel
theorem hleft0_16 : Calc.port (curve false 28334198897217871282176 28334198897217871282176) left0_16 = true := by decide +kernel
theorem hleft0_17 : Calc.port (curve false 85002596691653613846528 28334198897217871282176) left0_17 = true := by decide +kernel
theorem hleft0_18 : Calc.port (curve false 141670994486089356410880 28334198897217871282176) left0_18 = true := by decide +kernel
theorem hleft0_19 : Calc.port (curve false 198339392280525098975232 28334198897217871282176) left0_19 = true := by decide +kernel
theorem hleft0_20 : Calc.port (curve false 255007790074960841539584 28334198897217871282176) left0_20 = true := by decide +kernel
theorem hleft0_21 : Calc.port (curve false 311676187869396584103936 28334198897217871282176) left0_21 = true := by decide +kernel

end Layer
