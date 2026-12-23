module

public import Erdos302.Core
public import Erdos302.Levels.Jumps

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Erdos302.Levels.L00

open Erdos302 Erdos302.Levels

abbrev T := RowSpec.triple
abbrev K := RowSpec.kite
abbrev G := RowSpec.g3
abbrev S := RowSpec.scaledSelf
abbrev P := RowSpec.scaledPrev

def inactPrev : List (Nat × Nat) := []
def inactCur : List (Nat × Nat) := []


def certs : List (Nat × CertNode) := []

theorem check_ok :
    checkLevel ps_0 p_1 X_init X_1 9 K_SC
      jumps_0 jumps_1 inactPrev inactCur false certs = some mass_1 := rfl

end Erdos302.Levels.L00

end
