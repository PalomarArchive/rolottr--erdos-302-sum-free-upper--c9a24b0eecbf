module

public import Erdos302.Levels.L15.Base

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Erdos302.Levels.L15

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

theorem hChunk_13 : checkSpanAt ps_15 p_16 X_15 X_16 8 jumps_15 inactPrev inactCur false pref_13 jChunk_13 cChunk_13 = true := rfl

end Erdos302.Levels.L15

end
