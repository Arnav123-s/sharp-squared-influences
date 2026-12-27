-- SPDX-License-Identifier: Apache-2.0
import Proof.Cases12Block1
set_option maxHeartbeats 0
set_option maxRecDepth 18000
set_option Elab.async false
namespace Layer
open LocalPoly Token

theorem cgate12_3_9 : score shape12 line1 left1_3 right1_9 = true := by decide +kernel
theorem cgate12_3_5 : score shape12 line1 left1_3 right1_5 = true := by decide +kernel
theorem cgate12_3_3 : score shape12 line1 left1_3 right1_3 = true := by decide +kernel

end Layer
