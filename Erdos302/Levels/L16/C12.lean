module

public import Erdos302.Levels.L16.Base

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Erdos302.Levels.L16

open Erdos302 Erdos302.Levels

namespace C12
abbrev T := RowSpec.triple
abbrev K := RowSpec.kite
abbrev G := RowSpec.g3
abbrev S := RowSpec.scaledSelf
abbrev P := RowSpec.scaledPrev


end C12

open C12 in
def cChunk_12 : List (Nat × CertNode) := []

theorem hChunk_12 : checkSpanAt ps_16 p_17 X_16 X_17 8 jumps_16 inactPrev inactCur false pref_12 jChunk_12 cChunk_12 = true := rfl

end Erdos302.Levels.L16

end
