module

public import Erdos302.Levels.L04.Base
public import Erdos302.Levels.L04.C00
public import Erdos302.Levels.L04.C01
public import Erdos302.Levels.L04.C02
public import Erdos302.Levels.L04.C03
public import Erdos302.Levels.L04.C04
public import Erdos302.Levels.L04.C05
public import Erdos302.Levels.L04.C06
public import Erdos302.Levels.L04.C07
public import Erdos302.Levels.L04.C08
public import Erdos302.Levels.L04.C09
public import Erdos302.Levels.L04.C10
public import Erdos302.Levels.L04.C11
public import Erdos302.Levels.L04.C12
public import Erdos302.Levels.L04.C13
public import Erdos302.Levels.L04.C14
public import Erdos302.Levels.L04.C15
public import Erdos302.Levels.L04.C16
public import Erdos302.Levels.L04.C17
public import Erdos302.Levels.L04.C18
public import Erdos302.Levels.L04.C19

@[expose] public section

namespace Erdos302.Levels.L04

open Erdos302 Erdos302.Levels

def certs : List (Nat × CertNode) := (cChunk_0 ++ (cChunk_1 ++ (cChunk_2 ++ (cChunk_3 ++ (cChunk_4 ++ (cChunk_5 ++ (cChunk_6 ++ (cChunk_7 ++ (cChunk_8 ++ (cChunk_9 ++ (cChunk_10 ++ (cChunk_11 ++ (cChunk_12 ++ (cChunk_13 ++ (cChunk_14 ++ (cChunk_15 ++ (cChunk_16 ++ (cChunk_17 ++ (cChunk_18 ++ (cChunk_19 ++ []))))))))))))))))))))

theorem check_ok :
    checkLevel ps_4 p_5 X_4 X_5 9 K_SC
      jumps_4 jumps_5 inactPrev inactCur true certs = some mass_5 := by
  refine checkLevel_of_parts hValid hMerge hFC hFP ?_
  intro ftCur ftPrev h1 h2
  rw [← hjEq]
  unfold certs
  change checkJumpsAux p_5 9 _ _ _ _ ftCur ftPrev jumps_4 true pref_0 _ _ = true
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
  refine checkJumpsAux_of_span_append _ _ _ _ _ _ _ _ _ _ jChunk_14 cChunk_14 pref_14 _ _ (checkJumpsSpan_of_checkSpanAt hChunk_14 h1 h2) ?_
  refine checkJumpsAux_of_span_append _ _ _ _ _ _ _ _ _ _ jChunk_15 cChunk_15 pref_15 _ _ (checkJumpsSpan_of_checkSpanAt hChunk_15 h1 h2) ?_
  refine checkJumpsAux_of_span_append _ _ _ _ _ _ _ _ _ _ jChunk_16 cChunk_16 pref_16 _ _ (checkJumpsSpan_of_checkSpanAt hChunk_16 h1 h2) ?_
  refine checkJumpsAux_of_span_append _ _ _ _ _ _ _ _ _ _ jChunk_17 cChunk_17 pref_17 _ _ (checkJumpsSpan_of_checkSpanAt hChunk_17 h1 h2) ?_
  refine checkJumpsAux_of_span_append _ _ _ _ _ _ _ _ _ _ jChunk_18 cChunk_18 pref_18 _ _ (checkJumpsSpan_of_checkSpanAt hChunk_18 h1 h2) ?_
  refine checkJumpsAux_of_span_append _ _ _ _ _ _ _ _ _ _ jChunk_19 cChunk_19 pref_19 _ _ (checkJumpsSpan_of_checkSpanAt hChunk_19 h1 h2) ?_
  rfl

end Erdos302.Levels.L04

end
