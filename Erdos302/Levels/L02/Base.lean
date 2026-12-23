module

public import Erdos302.Core
public import Erdos302.Levels.Jumps

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Erdos302.Levels.L02

open Erdos302 Erdos302.Levels

def inactPrev : List (Nat × Nat) := [(1, 100001), (32, 96), (64, 192), (81, 162), (128, 384), (243, 486), (256, 768), (2048, 6144), (4096, 12288)]
def inactCur : List (Nat × Nat) := [(1, 100001), (64, 192), (81, 162), (125, 500), (128, 384), (243, 486), (250, 375), (256, 768), (512, 1536), (625, 2500), (729, 1458), (1024, 3072), (1250, 1875), (2048, 6144), (2187, 4374), (3125, 12500), (4096, 12288), (6250, 9375), (6561, 13122), (8192, 24576), (15625, 62500), (16384, 49152), (31250, 46875), (32768, 98304), (59049, 100001), (65536, 100001), (78125, 100001)]

def jChunk_0 : List (Nat × Nat) := [(6, 1), (12, 2), (24, 3), (30, 4), (40, 5), (48, 6), (72, 7), (90, 8), (96, 9), (108, 10), (120, 11), (150, 12), (162, 13), (180, 14), (216, 15), (240, 16), (288, 17), (324, 18), (360, 19), (384, 20), (400, 21), (480, 22), (500, 23), (640, 24), (675, 25), (720, 26), (768, 27), (864, 28), (960, 29), (1080, 30), (1125, 31), (1200, 32), (1350, 33), (1440, 34), (1600, 35), (1728, 36), (1800, 37), (2000, 38), (2160, 39), (2400, 40), (2700, 42), (2880, 43)]
def jChunk_1 : List (Nat × Nat) := [(3000, 44), (3375, 45), (3600, 46), (3750, 47), (4000, 48), (4320, 49), (4800, 50), (5400, 51), (5625, 52), (6000, 53), (6400, 54), (6750, 55), (7200, 56), (7500, 57), (8000, 58), (8640, 59), (9000, 60), (9375, 61)]
def jChunk_2 : List (Nat × Nat) := [(10125, 62), (10800, 63), (12000, 65), (12960, 67), (14400, 69), (15552, 71), (16875, 72), (18225, 73), (20000, 75), (21600, 77), (23328, 78), (25600, 80)]
def jChunk_3 : List (Nat × Nat) := [(27648, 82), (30000, 84), (34560, 87), (39366, 90), (45000, 92), (46875, 93), (50625, 94), (51200, 96), (58320, 99), (64800, 100), (67500, 103)]
def jChunk_4 : List (Nat × Nat) := [(76800, 106), (84375, 107), (87480, 110), (100000, 114)]

def pref_0 : List (Nat × Nat) := []
def pref_1 : List (Nat × Nat) := pref_0 ++ jChunk_0
def pref_2 : List (Nat × Nat) := pref_1 ++ jChunk_1
def pref_3 : List (Nat × Nat) := pref_2 ++ jChunk_2
def pref_4 : List (Nat × Nat) := pref_3 ++ jChunk_3

theorem hValid : jumpListValid X_3 jumps_3 = true := rfl
theorem hMerge : mergeCheck p_3 X_3 K_SC jumps_2 jumps_3 = some mass_3 := rfl
theorem hFC : (buildFtTrie ps_3 9 inactCur).isSome = true := rfl
theorem hFP : (if true then buildFtTrie ps_2 9 inactPrev else some .empty).isSome = true := rfl
theorem hjEq : (jChunk_0 ++ (jChunk_1 ++ (jChunk_2 ++ (jChunk_3 ++ (jChunk_4 ++ []))))) = jumps_3 := rfl

end Erdos302.Levels.L02

end
