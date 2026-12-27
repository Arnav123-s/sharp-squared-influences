-- SPDX-License-Identifier: Apache-2.0
import Proof.Cases22Block1
set_option maxHeartbeats 0
set_option maxRecDepth 18000
set_option Elab.async false
namespace Layer
open LocalPoly Token

theorem cgate22_3_3 : score shape22 line2 left1_3 right1_3 = true := by decide +kernel

end Layer
