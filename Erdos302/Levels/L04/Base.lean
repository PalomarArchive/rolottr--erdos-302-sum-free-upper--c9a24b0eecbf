module

public import Erdos302.Core
public import Erdos302.Levels.Jumps

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Erdos302.Levels.L04

open Erdos302 Erdos302.Levels

def inactPrev : List (Nat × Nat) := [(1, 100001), (49, 294), (64, 192), (81, 162), (98, 245), (125, 500), (128, 384), (147, 196), (243, 486), (250, 375), (256, 768), (343, 2058), (512, 1536), (625, 2500), (686, 1715), (729, 1458), (1024, 3072), (1029, 1372), (1250, 1875), (2048, 6144), (2187, 4374), (2401, 14406), (3125, 12500), (4096, 12288), (4802, 12005), (6250, 9375), (6561, 13122), (7203, 9604), (8192, 24576)]
def inactCur : List (Nat × Nat) := [(1, 100001), (11, 110), (25, 100), (32, 96), (49, 294), (64, 192), (81, 162), (98, 245), (121, 1210), (125, 500), (128, 384), (242, 726), (243, 486), (250, 375), (256, 768), (275, 330), (343, 2058), (363, 726), (484, 847), (512, 1536), (605, 726), (625, 2500), (686, 1715), (729, 1458), (1024, 3072), (1029, 1372), (1250, 1875)]

def jChunk_0 : List (Nat × Nat) := [(6, 1), (12, 2), (24, 3), (30, 4), (40, 5), (42, 6), (48, 7), (56, 8), (66, 9), (77, 10), (84, 11), (90, 12), (96, 13), (105, 14), (110, 15), (120, 16), (126, 17), (132, 18), (140, 19), (150, 20), (160, 21), (192, 22), (196, 23), (198, 24), (200, 25), (216, 26), (224, 27), (240, 28), (264, 29), (280, 30), (300, 31), (315, 32), (330, 33), (360, 34), (375, 35), (384, 36), (400, 37), (420, 38)]
def jChunk_1 : List (Nat × Nat) := [(432, 39), (448, 40), (462, 41), (490, 42), (500, 43), (550, 44), (588, 45), (600, 46), (616, 47), (630, 48), (672, 49), (720, 51), (735, 52)]
def jChunk_2 : List (Nat × Nat) := [(750, 53), (768, 54), (800, 55), (825, 56), (847, 57), (864, 58), (882, 59), (924, 60), (990, 61), (1050, 63), (1078, 64), (1100, 65), (1125, 66)]
def jChunk_3 : List (Nat × Nat) := [(1152, 67), (1176, 68), (1200, 69), (1260, 71), (1296, 72), (1350, 73), (1386, 74), (1440, 75), (1470, 77), (1568, 79)]
def jChunk_4 : List (Nat × Nat) := [(1650, 81), (1728, 83), (1800, 85), (1875, 86), (1960, 88), (2058, 90), (2156, 92), (2250, 94), (2352, 96)]
def jChunk_5 : List (Nat × Nat) := [(2450, 98), (2560, 100), (2673, 101), (2800, 104), (2916, 105), (3072, 108), (3200, 110)]
def jChunk_6 : List (Nat × Nat) := [(3360, 112), (3500, 115), (3645, 118), (3840, 120), (4000, 123), (4200, 124)]
def jChunk_7 : List (Nat × Nat) := [(4374, 126), (4608, 129), (4800, 132), (5000, 134), (5250, 137)]
def jChunk_8 : List (Nat × Nat) := [(5488, 140), (5760, 142), (6000, 145), (6272, 148), (6534, 150)]
def jChunk_9 : List (Nat × Nat) := [(6860, 154), (7168, 156), (7500, 159), (7840, 161), (8250, 162), (8400, 163)]
def jChunk_10 : List (Nat × Nat) := [(8448, 167), (9000, 168), (9075, 169), (9216, 173), (9702, 174), (9800, 175), (10000, 181), (10752, 186)]
def jChunk_11 : List (Nat × Nat) := [(11616, 191), (12500, 199), (13440, 204), (14256, 205), (14406, 206)]
def jChunk_12 : List (Nat × Nat) := [(14520, 210), (15246, 211), (15680, 217), (16875, 223)]
def jChunk_13 : List (Nat × Nat) := [(18150, 230), (19600, 237), (21120, 243), (22638, 245)]
def jChunk_14 : List (Nat × Nat) := [(22869, 251), (24640, 259)]
def jChunk_15 : List (Nat × Nat) := [(26620, 266), (28160, 268), (28672, 273), (30800, 276), (32076, 277), (32256, 279)]
def jChunk_16 : List (Nat × Nat) := [(32670, 287), (35200, 289), (36750, 291), (36960, 293), (37125, 300), (38500, 302), (40095, 305), (42000, 306)]
def jChunk_17 : List (Nat × Nat) := [(42240, 314), (44000, 317), (46200, 318), (46875, 319), (48000, 329), (50688, 332), (52800, 335)]
def jChunk_18 : List (Nat × Nat) := [(54675, 346), (57750, 348), (60368, 351), (62208, 362), (66000, 365), (68992, 368), (70000, 369)]
def jChunk_19 : List (Nat × Nat) := [(70875, 378), (75000, 380), (75460, 384), (78848, 386), (81648, 387), (82500, 390), (84375, 391), (85750, 398), (86240, 400), (87808, 401), (90750, 402), (92400, 403), (92928, 407), (94500, 410), (98000, 416), (99000, 417), (99825, 418), (100000, 420)]

def pref_0 : List (Nat × Nat) := []
def pref_1 : List (Nat × Nat) := pref_0 ++ jChunk_0
def pref_2 : List (Nat × Nat) := pref_1 ++ jChunk_1
def pref_3 : List (Nat × Nat) := pref_2 ++ jChunk_2
def pref_4 : List (Nat × Nat) := pref_3 ++ jChunk_3
def pref_5 : List (Nat × Nat) := pref_4 ++ jChunk_4
def pref_6 : List (Nat × Nat) := pref_5 ++ jChunk_5
def pref_7 : List (Nat × Nat) := pref_6 ++ jChunk_6
def pref_8 : List (Nat × Nat) := pref_7 ++ jChunk_7
def pref_9 : List (Nat × Nat) := pref_8 ++ jChunk_8
def pref_10 : List (Nat × Nat) := pref_9 ++ jChunk_9
def pref_11 : List (Nat × Nat) := pref_10 ++ jChunk_10
def pref_12 : List (Nat × Nat) := pref_11 ++ jChunk_11
def pref_13 : List (Nat × Nat) := pref_12 ++ jChunk_12
def pref_14 : List (Nat × Nat) := pref_13 ++ jChunk_13
def pref_15 : List (Nat × Nat) := pref_14 ++ jChunk_14
def pref_16 : List (Nat × Nat) := pref_15 ++ jChunk_15
def pref_17 : List (Nat × Nat) := pref_16 ++ jChunk_16
def pref_18 : List (Nat × Nat) := pref_17 ++ jChunk_17
def pref_19 : List (Nat × Nat) := pref_18 ++ jChunk_18

theorem hValid : jumpListValid X_5 jumps_5 = true := rfl
theorem hMerge : mergeCheck p_5 X_5 K_SC jumps_4 jumps_5 = some mass_5 := rfl
theorem hFC : (buildFtTrie ps_5 9 inactCur).isSome = true := rfl
theorem hFP : (if true then buildFtTrie ps_4 9 inactPrev else some .empty).isSome = true := rfl
theorem hjEq : (jChunk_0 ++ (jChunk_1 ++ (jChunk_2 ++ (jChunk_3 ++ (jChunk_4 ++ (jChunk_5 ++ (jChunk_6 ++ (jChunk_7 ++ (jChunk_8 ++ (jChunk_9 ++ (jChunk_10 ++ (jChunk_11 ++ (jChunk_12 ++ (jChunk_13 ++ (jChunk_14 ++ (jChunk_15 ++ (jChunk_16 ++ (jChunk_17 ++ (jChunk_18 ++ (jChunk_19 ++ [])))))))))))))))))))) = jumps_5 := rfl

end Erdos302.Levels.L04

end
