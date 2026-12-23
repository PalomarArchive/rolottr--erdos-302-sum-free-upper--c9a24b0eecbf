module

public import Erdos302.ExtData.Base
public import Erdos302.ExtData.E00
public import Erdos302.ExtData.E01
public import Erdos302.ExtData.E02
public import Erdos302.ExtData.E03
public import Erdos302.ExtData.E04
public import Erdos302.ExtData.E05
public import Erdos302.ExtData.E06
public import Erdos302.ExtData.E07
public import Erdos302.ExtData.E08
public import Erdos302.ExtData.E09

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Erdos302.ExtData

open Erdos302 Erdos302.Levels

def extWins : List ExtWin := (extChunk_0 ++ (extChunk_1 ++ (extChunk_2 ++ (extChunk_3 ++ (extChunk_4 ++ (extChunk_5 ++ (extChunk_6 ++ (extChunk_7 ++ (extChunk_8 ++ extChunk_9)))))))))

theorem hFresh : checkExtFreshAux 11 extWins .empty = true := rfl

theorem hMassSum : (extMass_0 + (extMass_1 + (extMass_2 + (extMass_3 + (extMass_4 + (extMass_5 + (extMass_6 + (extMass_7 + (extMass_8 + extMass_9))))))))) = extMass := rfl

theorem ext_check_ok :
    checkExtWindows ps_29 Q_extra 8 11 K_SC inactExt extWins = some extMass := by
  refine checkExtWindows_of_chunks hFT hFresh ?_
  intro ftExt hft
  unfold extWins
  rw [← hMassSum]
  refine checkExtChunkAux_append ps_29 Q_extra 8 11 K_SC ftExt extChunk_0 _ 0 extMass_0 _ (checkExtChunkAux_of_checkExtChunk hExt_0 hft) ?_
  refine checkExtChunkAux_append ps_29 Q_extra 8 11 K_SC ftExt extChunk_1 _ 0 extMass_1 _ (checkExtChunkAux_of_checkExtChunk hExt_1 hft) ?_
  refine checkExtChunkAux_append ps_29 Q_extra 8 11 K_SC ftExt extChunk_2 _ 0 extMass_2 _ (checkExtChunkAux_of_checkExtChunk hExt_2 hft) ?_
  refine checkExtChunkAux_append ps_29 Q_extra 8 11 K_SC ftExt extChunk_3 _ 0 extMass_3 _ (checkExtChunkAux_of_checkExtChunk hExt_3 hft) ?_
  refine checkExtChunkAux_append ps_29 Q_extra 8 11 K_SC ftExt extChunk_4 _ 0 extMass_4 _ (checkExtChunkAux_of_checkExtChunk hExt_4 hft) ?_
  refine checkExtChunkAux_append ps_29 Q_extra 8 11 K_SC ftExt extChunk_5 _ 0 extMass_5 _ (checkExtChunkAux_of_checkExtChunk hExt_5 hft) ?_
  refine checkExtChunkAux_append ps_29 Q_extra 8 11 K_SC ftExt extChunk_6 _ 0 extMass_6 _ (checkExtChunkAux_of_checkExtChunk hExt_6 hft) ?_
  refine checkExtChunkAux_append ps_29 Q_extra 8 11 K_SC ftExt extChunk_7 _ 0 extMass_7 _ (checkExtChunkAux_of_checkExtChunk hExt_7 hft) ?_
  refine checkExtChunkAux_append ps_29 Q_extra 8 11 K_SC ftExt extChunk_8 _ 0 extMass_8 _ (checkExtChunkAux_of_checkExtChunk hExt_8 hft) ?_
  exact checkExtChunkAux_of_checkExtChunk hExt_9 hft

end Erdos302.ExtData

end
