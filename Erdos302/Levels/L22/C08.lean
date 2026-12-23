module

public import Erdos302.Levels.L22.Base

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Erdos302.Levels.L22

open Erdos302 Erdos302.Levels

namespace C08
abbrev T := RowSpec.triple
abbrev K := RowSpec.kite
abbrev G := RowSpec.g3
abbrev S := RowSpec.scaledSelf
abbrev P := RowSpec.scaledPrev


end C08

open C08 in
def cChunk_8 : List (Nat × CertNode) := []

theorem hChunk_8 : checkSpanAt ps_22 p_23 X_22 X_23 8 jumps_22 inactPrev inactCur false pref_8 jChunk_8 cChunk_8 = true := rfl

end Erdos302.Levels.L22

end
