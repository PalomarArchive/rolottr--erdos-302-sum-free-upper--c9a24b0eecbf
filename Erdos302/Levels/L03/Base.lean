module

public import Erdos302.Core
public import Erdos302.Levels.Jumps

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Erdos302.Levels.L03

open Erdos302 Erdos302.Levels

def inactPrev : List (Nat × Nat) := [(1, 100001), (125, 500), (128, 384), (243, 486), (250, 375), (256, 768), (512, 1536), (625, 2500), (729, 1458), (1024, 3072), (1250, 1875), (2048, 6144), (2187, 4374), (3125, 12500), (4096, 12288), (59049, 100001), (65536, 100001), (78125, 100001)]
def inactCur : List (Nat × Nat) := [(1, 100001), (49, 294), (64, 192), (81, 162), (98, 245), (125, 500), (128, 384), (147, 196), (243, 486), (250, 375), (256, 768), (343, 2058), (512, 1536), (625, 2500), (686, 1715), (729, 1458), (1024, 3072), (1029, 1372), (1250, 1875), (2048, 6144), (2187, 4374), (2401, 14406), (3125, 12500), (4096, 12288)]

def jChunk_0 : List (Nat × Nat) := [(6, 1), (12, 2), (24, 3), (30, 4), (40, 5), (42, 6), (48, 7), (56, 8), (84, 9), (90, 10), (96, 11), (105, 12), (108, 13), (120, 14), (126, 15), (140, 16), (144, 17), (150, 18), (168, 19), (192, 20), (210, 21), (224, 22), (240, 23), (252, 24), (288, 25), (300, 26), (324, 27), (360, 28), (384, 30), (400, 31), (432, 32), (480, 33), (500, 34), (540, 35), (588, 36), (600, 37), (630, 38), (700, 39), (720, 40)]
def jChunk_1 : List (Nat × Nat) := [(750, 41), (768, 42), (800, 43), (840, 44), (882, 45), (972, 46), (1000, 47), (1050, 48), (1080, 49), (1120, 50), (1152, 51), (1200, 52), (1260, 53), (1350, 54), (1400, 55), (1440, 56)]
def jChunk_2 : List (Nat × Nat) := [(1568, 58), (1680, 59), (1750, 60), (1800, 61), (1875, 62), (1960, 63), (2058, 65), (2160, 66), (2250, 67), (2352, 68), (2450, 70), (2560, 71), (2688, 72)]
def jChunk_3 : List (Nat × Nat) := [(2800, 74), (2916, 75), (3024, 76), (3072, 77), (3200, 78), (3360, 79), (3500, 81), (3645, 83), (3840, 84), (4000, 86)]
def jChunk_4 : List (Nat × Nat) := [(4200, 87), (4374, 88), (4608, 90), (4800, 91), (5000, 92), (5250, 94), (5488, 95), (5760, 97)]
def jChunk_5 : List (Nat × Nat) := [(6000, 98), (6272, 100), (6615, 102), (6912, 104), (7200, 106), (7500, 107), (7840, 109), (8400, 110)]
def jChunk_6 : List (Nat × Nat) := [(8505, 112), (9000, 113), (9216, 115), (9800, 116), (10000, 118), (10752, 122), (11664, 125), (12544, 130)]
def jChunk_7 : List (Nat × Nat) := [(13500, 133), (14406, 134), (14580, 137), (15680, 139), (16875, 143), (18225, 147)]
def jChunk_8 : List (Nat × Nat) := [(19600, 151), (21168, 155), (23040, 158), (24500, 159), (25000, 163), (26880, 164)]
def jChunk_9 : List (Nat × Nat) := [(27000, 167), (28000, 168), (29160, 172), (32256, 174), (33600, 179), (36750, 181), (38400, 187), (42000, 188)]
def jChunk_10 : List (Nat × Nat) := [(43740, 194), (46875, 195), (48384, 197), (50000, 203), (54880, 205), (57344, 211), (63000, 212), (64512, 214), (64800, 215)]
def jChunk_11 : List (Nat × Nat) := [(65610, 220), (70000, 221), (75000, 230), (81648, 231), (84375, 232), (85750, 239), (87808, 240), (94500, 243)]
def jChunk_12 : List (Nat × Nat) := [(98000, 249), (100000, 251)]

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

theorem hValid : jumpListValid X_4 jumps_4 = true := rfl
theorem hMerge : mergeCheck p_4 X_4 K_SC jumps_3 jumps_4 = some mass_4 := rfl
theorem hFC : (buildFtTrie ps_4 9 inactCur).isSome = true := rfl
theorem hFP : (if true then buildFtTrie ps_3 9 inactPrev else some .empty).isSome = true := rfl
theorem hjEq : (jChunk_0 ++ (jChunk_1 ++ (jChunk_2 ++ (jChunk_3 ++ (jChunk_4 ++ (jChunk_5 ++ (jChunk_6 ++ (jChunk_7 ++ (jChunk_8 ++ (jChunk_9 ++ (jChunk_10 ++ (jChunk_11 ++ (jChunk_12 ++ []))))))))))))) = jumps_4 := rfl

end Erdos302.Levels.L03

end
