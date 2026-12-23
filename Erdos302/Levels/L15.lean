module

public import Erdos302.Levels.L15.Base
public import Erdos302.Levels.L15.C00
public import Erdos302.Levels.L15.C01
public import Erdos302.Levels.L15.C02
public import Erdos302.Levels.L15.C03
public import Erdos302.Levels.L15.C04
public import Erdos302.Levels.L15.C05
public import Erdos302.Levels.L15.C06
public import Erdos302.Levels.L15.C07
public import Erdos302.Levels.L15.C08
public import Erdos302.Levels.L15.C09
public import Erdos302.Levels.L15.C10
public import Erdos302.Levels.L15.C11
public import Erdos302.Levels.L15.C12
public import Erdos302.Levels.L15.C13

@[expose] public section

namespace Erdos302.Levels.L15

open Erdos302 Erdos302.Levels

def certs : List (Nat × CertNode) := (cChunk_0 ++ (cChunk_1 ++ (cChunk_2 ++ (cChunk_3 ++ (cChunk_4 ++ (cChunk_5 ++ (cChunk_6 ++ (cChunk_7 ++ (cChunk_8 ++ (cChunk_9 ++ (cChunk_10 ++ (cChunk_11 ++ (cChunk_12 ++ (cChunk_13 ++ []))))))))))))))

theorem check_ok :
    checkLevel ps_15 p_16 X_15 X_16 8 K_SC
      jumps_15 jumps_16 inactPrev inactCur false certs = some mass_16 := by
  refine checkLevel_of_parts hValid hMerge hFC hFP ?_
  intro ftCur ftPrev h1 h2
  rw [← hjEq]
  unfold certs
  change checkJumpsAux p_16 8 _ _ _ _ ftCur ftPrev jumps_15 false pref_0 _ _ = true
  refine checkJumpsAux_of_span_append _ _ _ _ _ _ _ _ _ _ jChunk_0 cChunk_0 pref_0 _ _ (checkJumpsSpan_of_checkSpanAt hChunk_0 h1 h2) ?_
  refine checkJumpsAux_of_span_append _ _ _ _ _ _ _ _ _ _ jChunk_1 cChunk_1 pref_1 _ _ (checkJumpsSpan_of_checkSpanAt hChunk_1 h1 h2) ?_
  refine checkJumpsAux_of_span_append _ _ _ _ _ _ _ _ _ _ jChunk_2 cChunk_2 pref_2 _ _ (checkJumpsSpan_of_checkSpanAt hChunk_2 h1 h2) ?_
  refine checkJumpsAux_of_span_append _ _ _ _ _ _ _ _ _ _ jChunk_3 cChunk_3 pref_3 _ _ (checkJumpsSpan_of_checkSpanAt hChunk_3 h1 h2) ?_
  refine checkJumpsAux_of_span_append _ _ _ _ _ _ _ _ _ _ jChunk_4 cChunk_4 pref_4 _ _ (checkJumpsSpan_of_checkSpanAt hChunk_4 h1 h2) ?_
  refine checkJumpsAux_of_span_append _ _ _ _ _ _ _ _ _ _ jChunk_5 cChunk_5 pref_5 _ _ (checkJumpsSpan_of_checkSpanAt hChunk_5 h1 h2) ?_
  refine checkJumpsAux_of_span_append _ _ _ _ _ _ _ _ _ _ jChunk_6 cChunk_6 pref_6 _ _ (checkJumpsSpan_of_checkSpanAt hChunk_6 h1 h2) ?_
  refine checkJumpsAux_of_span_append _ _ _ _ _ _ _ _ _ _ jChunk_7 cChunk_7 pref_7 _ _ (checkJumpsSpan_of_checkSpanAt hChunk_7 h1 h2) ?_
  refine checkJumpsAux_of_span_append _ _ _ _ _ _ _ _ _ _ jChunk_8 cChunk_8 pref_8 _ _ (checkJumpsSpan_of_checkSpanAt hChunk_8 h1 h2) ?_
  refine checkJumpsAux_of_span_append _ _ _ _ _ _ _ _ _ _ jChunk_9 cChunk_9 pref_9 _ _ (checkJumpsSpan_of_checkSpanAt hChunk_9 h1 h2) ?_
  refine checkJumpsAux_of_span_append _ _ _ _ _ _ _ _ _ _ jChunk_10 cChunk_10 pref_10 _ _ (checkJumpsSpan_of_checkSpanAt hChunk_10 h1 h2) ?_
  refine checkJumpsAux_of_span_append _ _ _ _ _ _ _ _ _ _ jChunk_11 cChunk_11 pref_11 _ _ (checkJumpsSpan_of_checkSpanAt hChunk_11 h1 h2) ?_
  refine checkJumpsAux_of_span_append _ _ _ _ _ _ _ _ _ _ jChunk_12 cChunk_12 pref_12 _ _ (checkJumpsSpan_of_checkSpanAt hChunk_12 h1 h2) ?_
  refine checkJumpsAux_of_span_append _ _ _ _ _ _ _ _ _ _ jChunk_13 cChunk_13 pref_13 _ _ (checkJumpsSpan_of_checkSpanAt hChunk_13 h1 h2) ?_
  rfl

end Erdos302.Levels.L15

end
