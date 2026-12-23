module

public import Erdos302.Levels.L25.Base

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Erdos302.Levels.L25

open Erdos302 Erdos302.Levels

namespace C06
abbrev T := RowSpec.triple
abbrev K := RowSpec.kite
abbrev G := RowSpec.g3
abbrev S := RowSpec.scaledSelf
abbrev P := RowSpec.scaledPrev


end C06

open C06 in
def cChunk_6 : List (Nat × CertNode) := []

theorem hChunk_6 : checkSpanAt ps_25 p_26 X_25 X_26 8 jumps_25 inactPrev inactCur false pref_6 jChunk_6 cChunk_6 = true := rfl

end Erdos302.Levels.L25

end
