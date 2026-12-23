module

public import Erdos302.Levels.L19.Base

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Erdos302.Levels.L19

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

theorem hChunk_8 : checkSpanAt ps_19 p_20 X_19 X_20 8 jumps_19 inactPrev inactCur false pref_8 jChunk_8 cChunk_8 = true := rfl

end Erdos302.Levels.L19

end
