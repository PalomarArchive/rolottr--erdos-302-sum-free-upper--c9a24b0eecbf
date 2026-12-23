module

public import Erdos302.Levels.L13.Base

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Erdos302.Levels.L13

open Erdos302 Erdos302.Levels

namespace C13
abbrev T := RowSpec.triple
abbrev K := RowSpec.kite
abbrev G := RowSpec.g3
abbrev S := RowSpec.scaledSelf
abbrev P := RowSpec.scaledPrev


end C13

open C13 in
def cChunk_13 : List (Nat × CertNode) := []

theorem hChunk_13 : checkSpanAt ps_13 p_14 X_13 X_14 8 jumps_13 inactPrev inactCur false pref_13 jChunk_13 cChunk_13 = true := rfl

end Erdos302.Levels.L13

end
