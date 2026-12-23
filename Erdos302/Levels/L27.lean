module

public import Erdos302.Levels.L27.Base
public import Erdos302.Levels.L27.C00
public import Erdos302.Levels.L27.C01
public import Erdos302.Levels.L27.C02
public import Erdos302.Levels.L27.C03
public import Erdos302.Levels.L27.C04
public import Erdos302.Levels.L27.C05
public import Erdos302.Levels.L27.C06

@[expose] public section

namespace Erdos302.Levels.L27

open Erdos302 Erdos302.Levels

def certs : List (Nat × CertNode) := (cChunk_0 ++ (cChunk_1 ++ (cChunk_2 ++ (cChunk_3 ++ (cChunk_4 ++ (cChunk_5 ++ (cChunk_6 ++ [])))))))

theorem check_ok :
    checkLevel ps_27 p_28 X_27 X_28 8 K_SC
      jumps_27 jumps_28 inactPrev inactCur false certs = some mass_28 := by
  refine checkLevel_of_parts hValid hMerge hFC hFP ?_
  intro ftCur ftPrev h1 h2
  rw [← hjEq]
  unfold certs
  change checkJumpsAux p_28 8 _ _ _ _ ftCur ftPrev jumps_27 false pref_0 _ _ = true
  refine checkJumpsAux_of_span_append _ _ _ _ _ _ _ _ _ _ jChunk_0 cChunk_0 pref_0 _ _ (checkJumpsSpan_of_checkSpanAt hChunk_0 h1 h2) ?_
  refine checkJumpsAux_of_span_append _ _ _ _ _ _ _ _ _ _ jChunk_1 cChunk_1 pref_1 _ _ (checkJumpsSpan_of_checkSpanAt hChunk_1 h1 h2) ?_
  refine checkJumpsAux_of_span_append _ _ _ _ _ _ _ _ _ _ jChunk_2 cChunk_2 pref_2 _ _ (checkJumpsSpan_of_checkSpanAt hChunk_2 h1 h2) ?_
  refine checkJumpsAux_of_span_append _ _ _ _ _ _ _ _ _ _ jChunk_3 cChunk_3 pref_3 _ _ (checkJumpsSpan_of_checkSpanAt hChunk_3 h1 h2) ?_
  refine checkJumpsAux_of_span_append _ _ _ _ _ _ _ _ _ _ jChunk_4 cChunk_4 pref_4 _ _ (checkJumpsSpan_of_checkSpanAt hChunk_4 h1 h2) ?_
  refine checkJumpsAux_of_span_append _ _ _ _ _ _ _ _ _ _ jChunk_5 cChunk_5 pref_5 _ _ (checkJumpsSpan_of_checkSpanAt hChunk_5 h1 h2) ?_
  refine checkJumpsAux_of_span_append _ _ _ _ _ _ _ _ _ _ jChunk_6 cChunk_6 pref_6 _ _ (checkJumpsSpan_of_checkSpanAt hChunk_6 h1 h2) ?_
  rfl

end Erdos302.Levels.L27

end
