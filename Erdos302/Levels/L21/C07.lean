module

public import Erdos302.Levels.L21.Base

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Erdos302.Levels.L21

open Erdos302 Erdos302.Levels

namespace C07
abbrev T := RowSpec.triple
abbrev K := RowSpec.kite
abbrev G := RowSpec.g3
abbrev S := RowSpec.scaledSelf
abbrev P := RowSpec.scaledPrev


end C07

open C07 in
def cChunk_7 : List (Nat × CertNode) := []

theorem hChunk_7 : checkSpanAt ps_21 p_22 X_21 X_22 8 jumps_21 inactPrev inactCur false pref_7 jChunk_7 cChunk_7 = true := rfl

end Erdos302.Levels.L21

end
