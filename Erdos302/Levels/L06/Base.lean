module

public import Erdos302.Core
public import Erdos302.Levels.Jumps

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Erdos302.Levels.L06

open Erdos302 Erdos302.Levels

def inactPrev : List (Nat × Nat) := [(1, 40001), (121, 1210), (125, 500), (128, 384), (169, 2028), (242, 726), (243, 486), (250, 375), (256, 768), (338, 1014), (343, 2058), (363, 726), (484, 847), (507, 1014), (512, 1536), (625, 2500), (676, 1521), (686, 1715), (729, 1458), (845, 1352)]
def inactCur : List (Nat × Nat) := [(1, 40001), (5, 20), (7, 42), (8, 24), (9, 18), (11, 110), (13, 156), (14, 35), (16, 48), (17, 272), (49, 294), (121, 1210), (125, 500), (128, 384), (169, 2028), (242, 726), (243, 486), (250, 375), (256, 768), (289, 4624), (338, 1014), (343, 2058), (363, 726)]

def jChunk_0 : List (Nat × Nat) := [(6, 1), (12, 2), (24, 3), (30, 4), (40, 5), (42, 6), (48, 7), (56, 8), (66, 9), (77, 10), (78, 11), (84, 12), (90, 13), (96, 14), (102, 15), (104, 16), (108, 17), (120, 18), (126, 19), (132, 20), (135, 21), (140, 22), (150, 23), (156, 24), (176, 25), (182, 26), (195, 27), (200, 28), (204, 30), (216, 31), (234, 32), (245, 33), (260, 34), (264, 35), (273, 36), (294, 37), (308, 40), (320, 41), (336, 42), (350, 43), (364, 44), (378, 45), (392, 47), (408, 49), (425, 50), (440, 51), (455, 53)]
def jChunk_1 : List (Nat × Nat) := [(476, 54), (495, 55), (520, 57), (560, 59), (585, 61), (624, 64), (663, 66), (714, 69), (765, 73), (816, 77), (875, 80), (935, 82)]
def jChunk_2 : List (Nat × Nat) := [(1000, 86), (1071, 90), (1144, 95), (1224, 100), (1309, 104), (1400, 109), (1496, 112)]
def jChunk_3 : List (Nat × Nat) := [(1600, 118), (1715, 123), (1836, 129), (1960, 134), (2100, 139), (2240, 144)]
def jChunk_4 : List (Nat × Nat) := [(2400, 150), (2560, 156), (2730, 162), (2904, 167)]
def jChunk_5 : List (Nat × Nat) := [(3234, 177), (3510, 178), (3600, 190), (4000, 200)]
def jChunk_6 : List (Nat × Nat) := [(4455, 210), (4950, 222), (5440, 223), (5488, 226), (5500, 234), (6000, 235), (6084, 236)]
def jChunk_7 : List (Nat × Nat) := [(6120, 247), (6800, 260), (7500, 262)]
def jChunk_8 : List (Nat × Nat) := [(7560, 274), (8400, 289), (9295, 290)]
def jChunk_9 : List (Nat × Nat) := [(9350, 305), (10000, 306), (10395, 323)]
def jChunk_10 : List (Nat × Nat) := [(11550, 339), (12500, 340), (13000, 343), (13005, 347), (13440, 352), (13600, 370), (14976, 373), (15246, 374), (15680, 380), (15895, 382), (15925, 385)]
def jChunk_11 : List (Nat × Nat) := [(16000, 399), (18150, 406), (18207, 410), (18252, 414), (19250, 426), (19448, 431), (20800, 433), (20808, 438), (21120, 444), (22253, 448), (22295, 451), (22638, 453), (22680, 463), (23800, 468), (24640, 476), (25432, 479), (25480, 481), (25740, 484), (26620, 491), (26730, 498), (27200, 504), (28672, 508), (29120, 511), (29155, 516), (30758, 517), (30800, 520), (31200, 524), (31212, 530), (32076, 531), (32256, 533), (32670, 541), (33280, 546), (33320, 551), (35200, 553), (35490, 557), (35700, 562), (36750, 564), (36960, 566), (37125, 573), (37752, 576), (38080, 581), (38500, 583), (39936, 584)]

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

theorem hValid : jumpListValid X_7 jumps_7 = true := rfl
theorem hMerge : mergeCheck p_7 X_7 K_SC jumps_6 jumps_7 = some mass_7 := rfl
theorem hFC : (buildFtTrie ps_7 8 inactCur).isSome = true := rfl
theorem hFP : (if true then buildFtTrie ps_6 8 inactPrev else some .empty).isSome = true := rfl
theorem hjEq : (jChunk_0 ++ (jChunk_1 ++ (jChunk_2 ++ (jChunk_3 ++ (jChunk_4 ++ (jChunk_5 ++ (jChunk_6 ++ (jChunk_7 ++ (jChunk_8 ++ (jChunk_9 ++ (jChunk_10 ++ (jChunk_11 ++ [])))))))))))) = jumps_7 := rfl

end Erdos302.Levels.L06

end
