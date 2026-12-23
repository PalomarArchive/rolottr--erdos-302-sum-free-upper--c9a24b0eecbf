module

public import Erdos302.Core
public import Erdos302.Levels.Jumps

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Erdos302.Levels.L13

open Erdos302 Erdos302.Levels

def inactPrev : List (Nat × Nat) := []
def inactCur : List (Nat × Nat) := [(1, 36001), (7, 42), (8, 24), (11, 110), (13, 156), (14, 35), (16, 48), (17, 272), (19, 342), (21, 28), (22, 66)]

def jChunk_0 : List (Nat × Nat) := [(6, 1), (12, 2), (24, 3), (30, 4), (40, 5), (42, 6), (48, 7), (56, 8), (66, 9), (77, 10), (78, 11), (84, 12), (90, 13), (96, 14), (102, 15), (104, 16), (108, 17), (114, 18), (120, 19), (126, 20), (132, 21), (135, 22), (138, 23), (140, 24), (150, 25), (156, 26), (174, 27), (176, 28), (182, 29), (186, 30), (190, 31), (196, 33), (204, 34), (216, 36), (222, 37), (234, 38), (245, 39), (246, 40), (255, 41), (258, 42), (264, 43), (273, 44), (276, 45), (294, 46), (308, 50), (320, 51), (336, 53), (348, 54), (350, 56), (364, 57), (372, 58), (378, 59), (391, 61), (405, 62), (420, 65), (435, 66), (444, 67), (450, 69), (468, 71), (486, 73), (492, 74), (496, 75), (516, 76), (522, 78), (540, 80), (560, 82), (580, 84), (608, 89), (660, 93), (702, 97), (703, 98), (741, 102), (780, 103), (798, 108), (850, 111), (858, 116), (910, 120), (946, 127), (1035, 132), (1050, 139), (1116, 142), (1155, 151), (1280, 161), (1290, 162), (1360, 164), (1408, 177), (1560, 189), (1664, 191), (1716, 207), (1904, 221), (2030, 223), (2064, 224), (2072, 225), (2093, 241), (2325, 253), (2408, 254), (2475, 256)]
def jChunk_1 : List (Nat × Nat) := [(2552, 278), (2835, 293), (2838, 294), (3116, 321), (3458, 338), (3612, 339), (3774, 340)]
def jChunk_2 : List (Nat × Nat) := [(3800, 370), (4216, 389), (4386, 390), (4472, 391), (4500, 394), (4640, 423), (5145, 447), (5160, 448), (5418, 449), (5488, 454), (5535, 455), (5550, 456)]
def jChunk_3 : List (Nat × Nat) := [(5658, 483), (6279, 513), (6450, 514), (6696, 522), (6708, 523), (6734, 524), (6882, 525)]
def jChunk_4 : List (Nat × Nat) := [(6900, 552), (7548, 553), (7568, 554), (7595, 555), (7626, 556), (7657, 583), (7826, 584), (7998, 585), (8160, 593), (8170, 594), (8184, 600), (8214, 601), (8364, 602)]
def jChunk_5 : List (Nat × Nat) := [(8415, 629), (9280, 630), (9288, 632), (9338, 668), (9546, 669), (9982, 680), (10045, 681), (10062, 682), (10086, 683), (10101, 684), (10212, 685)]
def jChunk_6 : List (Nat × Nat) := [(10285, 720), (11396, 761), (11739, 762), (11868, 763), (12180, 778), (12432, 780)]
def jChunk_7 : List (Nat × Nat) := [(12544, 820), (13915, 868), (14448, 870), (14858, 885), (14924, 886), (14964, 887), (14985, 888), (15050, 890), (15252, 891)]
def jChunk_8 : List (Nat × Nat) := [(15300, 931)]
def jChunk_9 : List (Nat × Nat) := [(16974, 987), (17415, 988), (18060, 991), (18125, 1009), (18204, 1010), (18352, 1011), (18450, 1013), (18662, 1058)]
def jChunk_10 : List (Nat × Nat) := [(20700, 1121), (20898, 1123), (21156, 1124), (21328, 1125), (22103, 1140), (22140, 1142), (22188, 1143), (22446, 1145), (22496, 1150), (22770, 1203)]
def jChunk_11 : List (Nat × Nat) := [(25245, 1266), (26144, 1271), (26970, 1286), (27060, 1290), (27417, 1294), (27776, 1356)]
def jChunk_12 : List (Nat × Nat) := [(30800, 1430), (31863, 1434), (32890, 1454), (33540, 1455), (33670, 1459), (33880, 1530)]
def jChunk_13 : List (Nat × Nat) := [(36000, 1566)]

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

theorem hValid : jumpListValid X_14 jumps_14 = true := rfl
theorem hMerge : mergeCheck p_14 X_14 K_SC jumps_13 jumps_14 = some mass_14 := rfl
theorem hFC : (buildFtTrie ps_14 8 inactCur).isSome = true := rfl
theorem hFP : (if false then buildFtTrie ps_13 8 inactPrev else some .empty).isSome = true := rfl
theorem hjEq : (jChunk_0 ++ (jChunk_1 ++ (jChunk_2 ++ (jChunk_3 ++ (jChunk_4 ++ (jChunk_5 ++ (jChunk_6 ++ (jChunk_7 ++ (jChunk_8 ++ (jChunk_9 ++ (jChunk_10 ++ (jChunk_11 ++ (jChunk_12 ++ (jChunk_13 ++ [])))))))))))))) = jumps_14 := rfl

end Erdos302.Levels.L13

end
