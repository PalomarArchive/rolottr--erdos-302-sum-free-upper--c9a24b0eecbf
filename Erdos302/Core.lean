module

@[expose] public section

/-
Pure Lean 4 (`Init`-only, ZERO Mathlib imports) computational kernel verifiers for Erdős #302.

All hot-loop predicates use primitive `Nat.blt` / `Nat.ble` / `Nat.beq` (zero `Decidable`
proof-term construction during kernel `whnf` reduction). Smoothness is checked directly via
`isSmoothBool` on small-primes-first lists (`psCur.reverse`), eliminating global `genSmoothList`
and `BoolTrie.ofList` construction per chunk; `scaledSelf`/`scaledPrev` rows enumerate smooth
numbers on demand up to `m` only. Both level checks (`checkLevel_of_parts`) and exterior window
checks (`checkExtWindows_of_chunks`) decompose into independent sub-module theorems so every
Lean module compiles in low RAM (< 4 GiB) and fast wall time (< 60s).
-/

namespace Erdos302

/-! ## Step-Function Evaluation, Jump-List Validity, and 3-Way Merge -/
section CoreStepMerge

def evalStepAux (acc : Nat) : List (Nat × Nat) → Nat → Nat
  | [], _ => acc
  | (a, v) :: rest, n => if Nat.blt n a then acc else evalStepAux v rest n

def evalStep (J : List (Nat × Nat)) (n : Nat) : Nat :=
  evalStepAux 0 J n

def jumpListValidAux (prevA prevV X : Nat) : List (Nat × Nat) → Bool
  | [] => true
  | (a, v) :: rest =>
      Nat.blt prevA a && Nat.ble a X && Nat.ble prevV v && jumpListValidAux a v X rest

def jumpListValid (X : Nat) (J : List (Nat × Nat)) : Bool :=
  jumpListValidAux 0 0 X J

def advanceJumps (pos v : Nat) : List (Nat × Nat) → Nat × List (Nat × Nat)
  | [] => (v, [])
  | (a, v') :: rest =>
      if Nat.ble a pos then advanceJumps pos v' rest else (v, (a, v') :: rest)

def nextBreak (cap : Nat) : List (Nat × Nat) → Nat
  | [] => cap
  | (a, _) :: _ => min cap a

def mergeCheckAux (X K : Nat) :
    Nat → Nat → Nat → Nat → Nat → List (Nat × Nat) → List (Nat × Nat) → List (Nat × Nat) → Nat → Option Nat
  | 0, _, _, _, _, _, _, _, _ => none
  | fuel + 1, pos, vC, vP, vD, jC, jP, jD, acc =>
      if Nat.blt X pos then some acc
      else
        let (vC', jC') := advanceJumps pos vC jC
        let (vP', jP') := advanceJumps pos vP jP
        let (vD', jD') := advanceJumps pos vD jD
        if Nat.ble (vP' + vD') vC' then
          let d := vC' - (vP' + vD')
          let hi := min (nextBreak (X + 1) jC') (min (nextBreak (X + 1) jP') (nextBreak (X + 1) jD'))
          if Nat.blt pos hi then
            let seg := (K * d * (hi - pos)) / (pos * hi)
            mergeCheckAux X K fuel hi vC' vP' vD' jC' jP' jD' (acc + seg)
          else none
        else none

def mergeCheck (p X K : Nat) (jP jC : List (Nat × Nat)) : Option Nat :=
  let jD := jC.map (fun av => (p * av.1, av.2))
  let fuel := jC.length + jP.length + jD.length + 5
  mergeCheckAux X K fuel 1 0 0 0 jC jP jD 0

end CoreStepMerge

/-! ## Elementary Smoothness & Primality Checkers -/
section CorePrimeSmooth

def divOutPrime : Nat → Nat → Nat → Nat
  | 0, _, n => n
  | f + 1, p, n =>
      if Nat.ble p 1 then n
      else if Nat.beq (n % p) 0 then divOutPrime f p (n / p)
      else n

/-- Fast `ps`-smoothness check with early exit on `n = 1` and fast-path skip when `n % p ≠ 0`. -/
def isSmoothBool : List Nat → Nat → Bool
  | [], n => Nat.beq n 1
  | p :: ps, n =>
      if Nat.beq n 0 then false
      else if Nat.beq n 1 then true
      else if Nat.beq (n % p) 0 then isSmoothBool ps (divOutPrime 20 p (n / p))
      else isSmoothBool ps n

/-- Largest power `p^e ≤ X` (up to `e ≤ f`), starting from `acc`. -/
def powUpTo (p X : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | f + 1, acc =>
      if Nat.ble p 1 then acc
      else if Nat.blt X (acc * p) then acc
      else powUpTo p X f (acc * p)

/-- Universal `ps`-smooth product `∏_{p ∈ ps} p^{⌊log_p X⌋}`: every `ps`-smooth `v ≤ X` divides `smoothProd X ps`,
    and conversely any `v > 0` with `(smoothProd X ps) % v == 0` is `ps`-smooth in O(1) GMP kernel reduction. -/
def smoothProd (X : Nat) : List Nat → Nat
  | [] => 1
  | p :: ps => powUpTo p X 20 1 * smoothProd X ps

def isPrimeAux (n : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | f + 1, d =>
      if Nat.blt n (d * d) then true
      else if Nat.beq (n % d) 0 then false
      else isPrimeAux n f (d + 1)

def isPrimeBool (n : Nat) : Bool :=
  if Nat.blt n 2 then false else isPrimeAux n n 2

end CorePrimeSmooth

/-! ## Active-Support Divisor Check -/
section CoreActiveSupport

def mulPrimePows (p : Nat) : Nat → Nat → Nat → List Nat → List Nat
  | 0, _, _, acc => acc
  | f + 1, cur, n, acc =>
      if Nat.beq (n % p) 0 then mulPrimePows p f (cur * p) (n / p) ((cur * p) :: acc)
      else acc

def smoothSqDivisorsAux : List Nat → Nat → List Nat → List Nat
  | [], _, acc => acc
  | p :: ps, s, acc =>
      if Nat.ble p 1 || !(Nat.beq (s % p) 0) then smoothSqDivisorsAux ps s acc
      else
        let pows := mulPrimePows p 40 1 (s * s) [1]
        let acc' := pows.foldl (fun l pk => l ++ acc.map (pk * ·)) []
        smoothSqDivisorsAux ps s acc'

def isActiveBound (ps : List Nat) (m s : Nat) : Bool :=
  if Nat.ble s 1 || Nat.blt m s then false
  else
    let sq := s * s
    (smoothSqDivisorsAux ps s [1]).any fun k =>
      Nat.ble 1 k && Nat.blt k s &&
        (Nat.ble (s + sq / k) m ||
         (Nat.blt (2 * k) s && Nat.ble (sq / k - s) m) ||
         Nat.blt s (2 * k))

end CoreActiveSupport

/-! ## 4-Way Radix Tries (`QuadTrie` and `BoolTrie`) -/
section CoreRadixTries

inductive QuadTrie where
  | empty : QuadTrie
  | leaf (val : Nat) : QuadTrie
  | node (c0 c1 c2 c3 : QuadTrie) : QuadTrie

def QuadTrie.get : Nat → Nat → QuadTrie → Nat
  | _, _, .empty => 0
  | 0, _, .leaf v => v
  | 0, _, .node _ _ _ _ => 0
  | _ + 1, _, .leaf _ => 0
  | d + 1, k, .node c0 c1 c2 c3 =>
      match k % 4 with
      | 0 => c0.get d (k / 4)
      | 1 => c1.get d (k / 4)
      | 2 => c2.get d (k / 4)
      | _ => c3.get d (k / 4)

def QuadTrie.add : Nat → Nat → Nat → QuadTrie → QuadTrie
  | 0, _, w, .empty => .leaf w
  | 0, _, w, .leaf v => .leaf (v + w)
  | 0, _, _, t => t
  | d + 1, k, w, .empty =>
      match k % 4 with
      | 0 => .node (QuadTrie.empty.add d (k / 4) w) .empty .empty .empty
      | 1 => .node .empty (QuadTrie.empty.add d (k / 4) w) .empty .empty
      | 2 => .node .empty .empty (QuadTrie.empty.add d (k / 4) w) .empty
      | _ => .node .empty .empty .empty (QuadTrie.empty.add d (k / 4) w)
  | d + 1, k, w, .node c0 c1 c2 c3 =>
      match k % 4 with
      | 0 => .node (c0.add d (k / 4) w) c1 c2 c3
      | 1 => .node c0 (c1.add d (k / 4) w) c2 c3
      | 2 => .node c0 c1 (c2.add d (k / 4) w) c3
      | _ => .node c0 c1 c2 (c3.add d (k / 4) w)
  | _ + 1, _, _, t => t

def QuadTrie.set : Nat → Nat → Nat → QuadTrie → QuadTrie
  | 0, _, w, .empty => .leaf w
  | 0, _, w, .leaf _ => .leaf w
  | 0, _, _, t => t
  | d + 1, k, w, .empty =>
      match k % 4 with
      | 0 => .node (QuadTrie.empty.set d (k / 4) w) .empty .empty .empty
      | 1 => .node .empty (QuadTrie.empty.set d (k / 4) w) .empty .empty
      | 2 => .node .empty .empty (QuadTrie.empty.set d (k / 4) w) .empty
      | _ => .node .empty .empty .empty (QuadTrie.empty.set d (k / 4) w)
  | d + 1, k, w, .node c0 c1 c2 c3 =>
      match k % 4 with
      | 0 => .node (c0.set d (k / 4) w) c1 c2 c3
      | 1 => .node c0 (c1.set d (k / 4) w) c2 c3
      | 2 => .node c0 c1 (c2.set d (k / 4) w) c3
      | _ => .node c0 c1 c2 (c3.set d (k / 4) w)
  | _ + 1, _, _, t => t

def QuadTrie.allLe (D : Nat) : QuadTrie → Bool
  | .empty => true
  | .leaf v => Nat.ble v D
  | .node c0 c1 c2 c3 => c0.allLe D && c1.allLe D && c2.allLe D && c3.allLe D

def QuadTrie.addList (d w : Nat) (vs : List Nat) (t : QuadTrie) : QuadTrie :=
  vs.foldl (fun acc v => acc.add d v w) t

/-- Radix base `2^40` for GMP bit-packed vertex-weight buckets inside a depth-4 `QuadTrie` (256 buckets). -/
def packBase : Nat := 1099511627776

def QuadTrie.addPack : Nat → Nat → Nat → QuadTrie → QuadTrie
  | 0, k, w, .empty => .leaf (w * (packBase ^ k))
  | 0, k, w, .leaf v => .leaf (v + w * (packBase ^ k))
  | 0, _, _, t => t
  | d + 1, k, w, .empty =>
      let r := k % 4
      let q := k / 4
      if Nat.blt r 2 then
        if Nat.beq r 0 then .node (QuadTrie.empty.addPack d q w) .empty .empty .empty
        else .node .empty (QuadTrie.empty.addPack d q w) .empty .empty
      else
        if Nat.beq r 2 then .node .empty .empty (QuadTrie.empty.addPack d q w) .empty
        else .node .empty .empty .empty (QuadTrie.empty.addPack d q w)
  | d + 1, k, w, .node c0 c1 c2 c3 =>
      let r := k % 4
      let q := k / 4
      if Nat.blt r 2 then
        if Nat.beq r 0 then .node (c0.addPack d q w) c1 c2 c3
        else .node c0 (c1.addPack d q w) c2 c3
      else
        if Nat.beq r 2 then .node c0 c1 (c2.addPack d q w) c3
        else .node c0 c1 c2 (c3.addPack d q w)
  | _ + 1, _, _, t => t

def QuadTrie.addPackList (d w : Nat) : List Nat → QuadTrie → QuadTrie
  | [], t => t
  | v :: vs, t => QuadTrie.addPackList d w vs (t.addPack d v w)

def checkDigits (D : Nat) : Nat → Nat → Bool
  | 0, acc => Nat.beq acc 0
  | fuel + 1, acc =>
      if Nat.beq acc 0 then true
      else Nat.ble (acc % packBase) D && checkDigits D fuel (acc / packBase)

def QuadTrie.allLePack (maxSlot D : Nat) : QuadTrie → Bool
  | .empty => true
  | .leaf v => checkDigits D maxSlot v
  | .node c0 c1 c2 c3 =>
      c0.allLePack maxSlot D && c1.allLePack maxSlot D &&
      c2.allLePack maxSlot D && c3.allLePack maxSlot D

inductive BoolTrie where
  | empty : BoolTrie
  | leaf : BoolTrie
  | node (c0 c1 c2 c3 : BoolTrie) : BoolTrie

def BoolTrie.mem : Nat → Nat → BoolTrie → Bool
  | _, _, .empty => false
  | 0, _, .leaf => true
  | 0, _, .node _ _ _ _ => false
  | _ + 1, _, .leaf => false
  | d + 1, k, .node c0 c1 c2 c3 =>
      match k % 4 with
      | 0 => c0.mem d (k / 4)
      | 1 => c1.mem d (k / 4)
      | 2 => c2.mem d (k / 4)
      | _ => c3.mem d (k / 4)

def BoolTrie.insert : Nat → Nat → BoolTrie → BoolTrie
  | 0, _, .empty => .leaf
  | 0, _, .leaf => .leaf
  | 0, _, t => t
  | d + 1, k, .empty =>
      match k % 4 with
      | 0 => .node (BoolTrie.empty.insert d (k / 4)) .empty .empty .empty
      | 1 => .node .empty (BoolTrie.empty.insert d (k / 4)) .empty .empty
      | 2 => .node .empty .empty (BoolTrie.empty.insert d (k / 4)) .empty
      | _ => .node .empty .empty .empty (BoolTrie.empty.insert d (k / 4))
  | d + 1, k, .node c0 c1 c2 c3 =>
      match k % 4 with
      | 0 => .node (c0.insert d (k / 4)) c1 c2 c3
      | 1 => .node c0 (c1.insert d (k / 4)) c2 c3
      | 2 => .node c0 c1 (c2.insert d (k / 4)) c3
      | _ => .node c0 c1 c2 (c3.insert d (k / 4))
  | _ + 1, _, t => t

def BoolTrie.ofList (d : Nat) (l : List Nat) : BoolTrie :=
  l.foldl (fun t x => t.insert d x) .empty

end CoreRadixTries

/-! ## Smooth Enumeration, Inactive Tries, LP & Branch Checkers -/
section CoreCertVerifier

def mulPowsUpTo : Nat → Nat → Nat → Nat → List Nat → List Nat
  | 0, _, _, _, acc => acc
  | f + 1, p, X, cur, acc =>
      if Nat.blt X cur then acc
      else if Nat.ble p 1 then cur :: acc
      else mulPowsUpTo f p X (cur * p) (cur :: acc)

def genSmoothList : List Nat → Nat → List Nat
  | [], X => if Nat.ble 1 X then [1] else []
  | p :: ps, X =>
      (genSmoothList ps X).foldl (fun acc x => mulPowsUpTo 20 p X x acc) []

def buildFtTrieAux (ps : List Nat) (d : Nat) : List (Nat × Nat) → QuadTrie → Option QuadTrie
  | [], t => some t
  | (s, ft) :: rest, t =>
      if Nat.blt 0 ft && Nat.blt s (4 ^ d) && !(isActiveBound ps (ft - 1) s) then
        buildFtTrieAux ps d rest (t.set d s ft)
      else none

def buildFtTrie (ps : List Nat) (d : Nat) (inact : List (Nat × Nat)) : Option QuadTrie :=
  buildFtTrieAux ps d inact .empty

inductive RowSpec where
  | triple (a b c : Nat)
  | kite (g : Nat)
  | g3 (g a1 b1 c1 a2 b2 c2 a3 b3 c3 : Nat)
  | scaledSelf (g m : Nat)
  | scaledPrev (g m : Nat)

inductive CertNode where
  | lp (D : Nat) (rows : List (RowSpec × Nat))
  | branch (a b c : Nat) (subA subB subC : CertNode)

def listMemBool (l : List Nat) (x : Nat) : Bool :=
  l.any (Nat.beq · x)

def listDedup : List Nat → List Nat
  | [] => []
  | x :: xs => if listMemBool xs x then listDedup xs else x :: listDedup xs

def listDisjoint (forb vs : List Nat) : Bool :=
  forb.isEmpty || vs.all (fun v => !(listMemBool forb v))

def checkOneRow (d n XPrev : Nat) (forb : List Nat)
    (smoothM : Nat) (psCur psPrev : List Nat) (ftCur ftPrev : QuadTrie)
    (jCurPrefix jPrev : List (Nat × Nat)) (usePrev : Bool) : RowSpec → Option (List Nat × Nat)
  | .triple a b c =>
      if Nat.blt 0 a && Nat.blt a b && Nat.blt b c && Nat.ble c n &&
         Nat.beq (a * (b + c)) (b * c) &&
         Nat.beq (smoothM % a) 0 && Nat.beq (smoothM % b) 0 && Nat.beq (smoothM % c) 0 &&
         listDisjoint forb [a, b, c] then
        some ([a, b, c], 1)
      else none
  | .kite g =>
      let vs := [2 * g, 3 * g, 4 * g, 6 * g, 12 * g]
      if Nat.blt 0 g && Nat.ble (12 * g) n &&
         Nat.beq (smoothM % 2) 0 && Nat.beq (smoothM % 3) 0 && Nat.beq (smoothM % g) 0 &&
         listDisjoint forb vs then
        some (vs, 2)
      else none
  | .g3 g a1 b1 c1 a2 b2 c2 a3 b3 c3 =>
      let ga1 := g * a1; let gb1 := g * b1; let gc1 := g * c1
      let ga2 := g * a2; let gb2 := g * b2; let gc2 := g * c2
      let ga3 := g * a3; let gb3 := g * b3; let gc3 := g * c3
      let ok1 := Nat.blt 0 ga1 && Nat.blt ga1 gb1 && Nat.blt gb1 gc1 && Nat.ble gc1 n &&
                 Nat.beq (ga1 * (gb1 + gc1)) (gb1 * gc1) &&
                 Nat.beq (smoothM % ga1) 0 && Nat.beq (smoothM % gb1) 0 && Nat.beq (smoothM % gc1) 0
      let ok2 := Nat.blt 0 ga2 && Nat.blt ga2 gb2 && Nat.blt gb2 gc2 && Nat.ble gc2 n &&
                 Nat.beq (ga2 * (gb2 + gc2)) (gb2 * gc2) &&
                 Nat.beq (smoothM % ga2) 0 && Nat.beq (smoothM % gb2) 0 && Nat.beq (smoothM % gc2) 0
      let ok3 := Nat.blt 0 ga3 && Nat.blt ga3 gb3 && Nat.blt gb3 gc3 && Nat.ble gc3 n &&
                 Nat.beq (ga3 * (gb3 + gc3)) (gb3 * gc3) &&
                 Nat.beq (smoothM % ga3) 0 && Nat.beq (smoothM % gb3) 0 && Nat.beq (smoothM % gc3) 0
      let disj3 := [ga1, gb1, gc1].all (fun x => !(listMemBool [ga2, gb2, gc2] x && listMemBool [ga3, gb3, gc3] x))
      let vs := listDedup [ga1, gb1, gc1, ga2, gb2, gc2, ga3, gb3, gc3]
      if ok1 && ok2 && ok3 && disj3 && listDisjoint forb vs then
        some (vs, 2)
      else none
  | .scaledSelf g m =>
      if Nat.blt 0 g && Nat.blt 0 m && Nat.blt m n && Nat.ble (g * m) n && Nat.beq (smoothM % g) 0 then
        let vs := ((genSmoothList psCur m).filter (fun s => Nat.ble (ftCur.get d s) m)).map (g * ·)
        if listDisjoint forb vs then
          some (vs, evalStep jCurPrefix m)
        else none
      else none
  | .scaledPrev g m =>
      if usePrev && Nat.blt 0 g && Nat.blt 0 m && Nat.ble (g * m) n && Nat.beq (smoothM % g) 0 then
        let m' := min m XPrev
        let vs := ((genSmoothList psPrev m').filter (fun s => Nat.ble (ftPrev.get d s) m)).map (g * ·)
        if listDisjoint forb vs then
          some (vs, evalStep jPrev m)
        else none
      else none

def checkRowsLP (d n XPrev : Nat) (forb : List Nat)
    (smoothM : Nat) (psCur psPrev : List Nat) (ftCur ftPrev : QuadTrie)
    (jCurPrefix jPrev : List (Nat × Nat)) (usePrev : Bool)
    (t : QuadTrie) (numAcc sumW : Nat) : List (RowSpec × Nat) → Option (QuadTrie × Nat × Nat)
  | [] => some (t, numAcc, sumW)
  | (.triple a b c, w) :: rest =>
      if Nat.blt 0 a && Nat.blt a b && Nat.blt b c && Nat.ble c n &&
         Nat.beq (a * (b + c)) (b * c) &&
         Nat.beq (smoothM % a) 0 && Nat.beq (smoothM % b) 0 && Nat.beq (smoothM % c) 0 &&
         (forb.isEmpty || (!(listMemBool forb a) && !(listMemBool forb b) && !(listMemBool forb c))) then
        checkRowsLP d n XPrev forb smoothM psCur psPrev ftCur ftPrev jCurPrefix jPrev usePrev
          (((t.addPack 5 a w).addPack 5 b w).addPack 5 c w) (numAcc + w) (sumW + 3 * w) rest
      else none
  | (spec, w) :: rest =>
      match checkOneRow d n XPrev forb smoothM psCur psPrev ftCur ftPrev jCurPrefix jPrev usePrev spec with
      | none => none
      | some (vs, dem) =>
          checkRowsLP d n XPrev forb smoothM psCur psPrev ftCur ftPrev jCurPrefix jPrev usePrev
            (QuadTrie.addPackList 5 w vs t) (numAcc + w * dem) (sumW + w * vs.length) rest

def checkCertNode (d n XPrev lb : Nat) (forb : List Nat)
    (smoothM : Nat) (psCur psPrev : List Nat) (ftCur ftPrev : QuadTrie)
    (jCurPrefix jPrev : List (Nat × Nat)) (usePrev : Bool) : CertNode → Bool
  | .lp D rows =>
      match checkRowsLP d n XPrev forb smoothM psCur psPrev ftCur ftPrev jCurPrefix jPrev usePrev .empty 0 0 rows with
      | none => false
      | some (t, num, sumW) =>
          Nat.blt sumW packBase && t.allLePack (n / 1024 + 1) D && Nat.blt (D * (lb - 1)) num
  | .branch a b c subA subB subC =>
      Nat.blt 0 a && Nat.blt a b && Nat.blt b c && Nat.ble c n &&
      Nat.beq (a * (b + c)) (b * c) &&
      Nat.beq (smoothM % a) 0 && Nat.beq (smoothM % b) 0 && Nat.beq (smoothM % c) 0 &&
      listDisjoint forb [a, b, c] &&
      checkCertNode d n XPrev (lb - 1) (a :: forb) smoothM psCur psPrev ftCur ftPrev jCurPrefix jPrev usePrev subA &&
      checkCertNode d n XPrev (lb - 1) (b :: forb) smoothM psCur psPrev ftCur ftPrev jCurPrefix jPrev usePrev subB &&
      checkCertNode d n XPrev (lb - 1) (c :: forb) smoothM psCur psPrev ftCur ftPrev jCurPrefix jPrev usePrev subC

def checkJumpsAux (p d XPrev : Nat) (smoothM : Nat) (psCur psPrev : List Nat)
    (ftCur ftPrev : QuadTrie) (jPrev : List (Nat × Nat)) (usePrev : Bool)
    (curPrefix : List (Nat × Nat)) :
    List (Nat × Nat) → List (Nat × CertNode) → Bool
  | [], _ => true
  | (a, v) :: restJ, certs =>
      let recV := evalStep jPrev a + evalStep curPrefix (a / p)
      if Nat.ble v recV then
        checkJumpsAux p d XPrev smoothM psCur psPrev ftCur ftPrev jPrev usePrev
          (curPrefix ++ [(a, v)]) restJ certs
      else
        match certs with
        | [] => false
        | (cn, cert) :: restC =>
            if Nat.beq cn a &&
               checkCertNode d a XPrev v [] smoothM psCur psPrev ftCur ftPrev curPrefix jPrev usePrev cert then
              checkJumpsAux p d XPrev smoothM psCur psPrev ftCur ftPrev jPrev usePrev
                (curPrefix ++ [(a, v)]) restJ restC
            else false

/-- Exact-span version of `checkJumpsAux`: succeeds iff `jChunk` consumes exactly `cChunk`. -/
def checkJumpsSpan (p d XPrev : Nat) (smoothM : Nat) (psCur psPrev : List Nat)
    (ftCur ftPrev : QuadTrie) (jPrev : List (Nat × Nat)) (usePrev : Bool)
    (curPrefix : List (Nat × Nat)) :
    List (Nat × Nat) → List (Nat × CertNode) → Bool
  | [], [] => true
  | [], _ :: _ => false
  | (a, v) :: restJ, certs =>
      let recV := evalStep jPrev a + evalStep curPrefix (a / p)
      if Nat.ble v recV then
        checkJumpsSpan p d XPrev smoothM psCur psPrev ftCur ftPrev jPrev usePrev
          (curPrefix ++ [(a, v)]) restJ certs
      else
        match certs with
        | [] => false
        | (cn, cert) :: restC =>
            if Nat.beq cn a &&
               checkCertNode d a XPrev v [] smoothM psCur psPrev ftCur ftPrev curPrefix jPrev usePrev cert then
              checkJumpsSpan p d XPrev smoothM psCur psPrev ftCur ftPrev jPrev usePrev
                (curPrefix ++ [(a, v)]) restJ restC
            else false

def checkLevel (psPrev : List Nat) (p XPrev XCur d K : Nat)
    (jPrev jC : List (Nat × Nat)) (inactPrev inactCur : List (Nat × Nat))
    (usePrev : Bool) (certs : List (Nat × CertNode)) : Option Nat :=
  if jumpListValid XCur jC then
    match mergeCheck p XCur K jPrev jC with
    | none => none
    | some mass =>
        let psCur := p :: psPrev
        let smoothM := smoothProd XCur psCur
        match buildFtTrie psCur d inactCur with
        | none => none
        | some ftCur =>
            match (if usePrev then buildFtTrie psPrev d inactPrev else some .empty) with
            | none => none
            | some ftPrev =>
                if checkJumpsAux p d XPrev smoothM psCur psPrev ftCur ftPrev jPrev usePrev [] jC certs then
                  some mass
                else none
  else none

def checkSpanAt (psPrev : List Nat) (p XPrev XCur d : Nat)
    (jPrev inactPrev inactCur : List (Nat × Nat)) (usePrev : Bool)
    (curPrefix jChunk : List (Nat × Nat)) (cChunk : List (Nat × CertNode)) : Bool :=
  let psCur := p :: psPrev
  let smoothM := smoothProd XCur psCur
  match buildFtTrie psCur d inactCur with
  | none => false
  | some ftCur =>
      match (if usePrev then buildFtTrie psPrev d inactPrev else some .empty) with
      | none => false
      | some ftPrev =>
          checkJumpsSpan p d XPrev smoothM psCur psPrev ftCur ftPrev jPrev usePrev curPrefix jChunk cChunk

theorem checkJumpsAux_of_span_append (p d XPrev : Nat) (smoothM : Nat) (psCur psPrev : List Nat)
    (ftCur ftPrev : QuadTrie) (jPrev : List (Nat × Nat)) (usePrev : Bool) :
    ∀ (j1 : List (Nat × Nat)) (c1 : List (Nat × CertNode))
      (curPrefix j2 : List (Nat × Nat)) (c2 : List (Nat × CertNode)),
      checkJumpsSpan p d XPrev smoothM psCur psPrev ftCur ftPrev jPrev usePrev curPrefix j1 c1 = true →
      checkJumpsAux p d XPrev smoothM psCur psPrev ftCur ftPrev jPrev usePrev (curPrefix ++ j1) j2 c2 = true →
      checkJumpsAux p d XPrev smoothM psCur psPrev ftCur ftPrev jPrev usePrev curPrefix (j1 ++ j2) (c1 ++ c2) = true
  | [], [], curPrefix, j2, c2, _, h2 => by
      simpa using h2
  | [], _ :: _, _, _, _, h1, _ => by
      simp [checkJumpsSpan] at h1
  | (a, v) :: restJ, c1, curPrefix, j2, c2, h1, h2 => by
      simp only [List.cons_append]
      unfold checkJumpsSpan at h1
      unfold checkJumpsAux
      dsimp only at h1 ⊢
      cases hrec : Nat.ble v (evalStep jPrev a + evalStep curPrefix (a / p)) with
      | true =>
          simp only [hrec, ↓reduceIte] at h1 ⊢
          have h2' : checkJumpsAux p d XPrev smoothM psCur psPrev ftCur ftPrev jPrev usePrev
              ((curPrefix ++ [(a, v)]) ++ restJ) j2 c2 = true := by
            simpa [List.append_assoc] using h2
          exact checkJumpsAux_of_span_append p d XPrev smoothM psCur psPrev ftCur ftPrev jPrev usePrev
            restJ c1 (curPrefix ++ [(a, v)]) j2 c2 h1 h2'
      | false =>
          simp only [hrec, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
          cases c1 with
          | nil => simp at h1
          | cons hd restC =>
              rcases hd with ⟨cn, cert⟩
              simp only [List.cons_append]
              dsimp only at h1 ⊢
              cases hcc : (Nat.beq cn a &&
                  checkCertNode d a XPrev v [] smoothM psCur psPrev ftCur ftPrev curPrefix jPrev usePrev cert) with
              | false => simp [hcc] at h1
              | true =>
                  simp only [hcc, ↓reduceIte] at h1 ⊢
                  have h2' : checkJumpsAux p d XPrev smoothM psCur psPrev ftCur ftPrev jPrev usePrev
                      ((curPrefix ++ [(a, v)]) ++ restJ) j2 c2 = true := by
                    simpa [List.append_assoc] using h2
                  exact checkJumpsAux_of_span_append p d XPrev smoothM psCur psPrev ftCur ftPrev jPrev usePrev
                    restJ restC (curPrefix ++ [(a, v)]) j2 c2 h1 h2'

theorem checkJumpsSpan_of_checkSpanAt {psPrev : List Nat} {p XPrev XCur d : Nat}
    {jPrev inactPrev inactCur : List (Nat × Nat)} {usePrev : Bool}
    {curPrefix jChunk : List (Nat × Nat)} {cChunk : List (Nat × CertNode)}
    {ftCur ftPrev : QuadTrie}
    (h : checkSpanAt psPrev p XPrev XCur d jPrev inactPrev inactCur usePrev curPrefix jChunk cChunk = true)
    (hFC : buildFtTrie (p :: psPrev) d inactCur = some ftCur)
    (hFP : (if usePrev then buildFtTrie psPrev d inactPrev else some .empty) = some ftPrev) :
    checkJumpsSpan p d XPrev (smoothProd XCur (p :: psPrev)) (p :: psPrev) psPrev
      ftCur ftPrev jPrev usePrev curPrefix jChunk cChunk = true := by
  unfold checkSpanAt at h
  dsimp only at h
  rw [hFC, hFP] at h
  exact h

theorem checkLevel_of_parts {psPrev : List Nat} {p XPrev XCur d K mass : Nat}
    {jPrev jC inactPrev inactCur : List (Nat × Nat)} {usePrev : Bool}
    {certs : List (Nat × CertNode)}
    (hValid : jumpListValid XCur jC = true)
    (hMerge : mergeCheck p XCur K jPrev jC = some mass)
    (hFC : (buildFtTrie (p :: psPrev) d inactCur).isSome = true)
    (hFP : (if usePrev then buildFtTrie psPrev d inactPrev else some .empty).isSome = true)
    (hJumps : ∀ ftCur ftPrev,
      buildFtTrie (p :: psPrev) d inactCur = some ftCur →
      (if usePrev then buildFtTrie psPrev d inactPrev else some .empty) = some ftPrev →
      checkJumpsAux p d XPrev (smoothProd XCur (p :: psPrev)) (p :: psPrev) psPrev
        ftCur ftPrev jPrev usePrev [] jC certs = true) :
    checkLevel psPrev p XPrev XCur d K jPrev jC inactPrev inactCur usePrev certs = some mass := by
  unfold checkLevel
  rw [hValid, hMerge]
  simp only [↓reduceIte]
  cases h1 : buildFtTrie (p :: psPrev) d inactCur with
  | none => rw [h1] at hFC; simp at hFC
  | some ftCur =>
      cases h2 : (if usePrev then buildFtTrie psPrev d inactPrev else some .empty) with
      | none => rw [h2] at hFP; simp at hFP
      | some ftPrev =>
          dsimp only
          rw [hJumps ftCur ftPrev h1 h2]
          rfl

end CoreCertVerifier

/-! ## Exterior Window Computational Checker -/
section CoreExterior

structure ExtWin where
  a : Nat
  b : Nat
  c : Nat
  L : Nat
  sa : Nat
  ra : Nat
  sb : Nat
  rb : Nat
  sc : Nat
  rc : Nat

def checkExtLabel (P_ps Q_extra : List Nat) (dFt : Nat) (ftExt : QuadTrie) (L x sx rx : Nat) : Bool :=
  Nat.blt 0 sx && Nat.blt 0 rx && Nat.beq (sx * rx) x &&
  isSmoothBool P_ps sx &&
  isSmoothBool Q_extra rx &&
  (Nat.beq sx 1 || (Nat.blt sx (4 ^ dFt) && Nat.blt sx (2 ^ 20) &&
    let ft := ftExt.get dFt sx
    Nat.blt 0 ft && Nat.ble L (rx * ft)))

def checkExtWinsAux (P_ps Q_extra : List Nat) (dFt dLbl K : Nat) (ftExt : QuadTrie) :
    List ExtWin → BoolTrie → Nat → Option Nat
  | [], _, acc => some acc
  | w :: rest, seen, acc =>
      let okTriple := Nat.blt 0 w.a && Nat.blt w.a w.b && Nat.blt w.b w.c &&
                      Nat.beq (w.a * (w.b + w.c)) (w.b * w.c) &&
                      Nat.blt w.c w.L && Nat.blt w.c (4 ^ dLbl)
      let okLabels :=
        checkExtLabel P_ps Q_extra dFt ftExt w.L w.a w.sa w.ra &&
        checkExtLabel P_ps Q_extra dFt ftExt w.L w.b w.sb w.rb &&
        checkExtLabel P_ps Q_extra dFt ftExt w.L w.c w.sc w.rc
      let okFresh := !(seen.mem dLbl w.a) && !(seen.mem dLbl w.b) && !(seen.mem dLbl w.c)
      if okTriple && okLabels && okFresh then
        let seen' := ((seen.insert dLbl w.a).insert dLbl w.b).insert dLbl w.c
        let seg := (K * (w.L - w.c)) / (w.c * w.L)
        checkExtWinsAux P_ps Q_extra dFt dLbl K ftExt rest seen' (acc + seg)
      else none

def checkExtWindows (P_ps Q_extra : List Nat) (dFt dLbl K : Nat)
    (inactExt : List (Nat × Nat)) (wins : List ExtWin) : Option Nat :=
  match buildFtTrie P_ps dFt inactExt with
  | none => none
  | some ftExt => checkExtWinsAux P_ps Q_extra dFt dLbl K ftExt wins .empty 0

/-- Per-chunk exterior window checker (checks triples, labels, and sums `seg` without global `seen`). -/
def checkExtChunkAux (P_ps Q_extra : List Nat) (dFt dLbl K : Nat) (ftExt : QuadTrie) :
    List ExtWin → Nat → Option Nat
  | [], acc => some acc
  | w :: rest, acc =>
      let okTriple := Nat.blt 0 w.a && Nat.blt w.a w.b && Nat.blt w.b w.c &&
                      Nat.beq (w.a * (w.b + w.c)) (w.b * w.c) &&
                      Nat.blt w.c w.L && Nat.blt w.c (4 ^ dLbl)
      let okLabels :=
        checkExtLabel P_ps Q_extra dFt ftExt w.L w.a w.sa w.ra &&
        checkExtLabel P_ps Q_extra dFt ftExt w.L w.b w.sb w.rb &&
        checkExtLabel P_ps Q_extra dFt ftExt w.L w.c w.sc w.rc
      if okTriple && okLabels then
        let seg := (K * (w.L - w.c)) / (w.c * w.L)
        checkExtChunkAux P_ps Q_extra dFt dLbl K ftExt rest (acc + seg)
      else none

def checkExtChunk (P_ps Q_extra : List Nat) (dFt dLbl K : Nat)
    (inactExt : List (Nat × Nat)) (wins : List ExtWin) : Option Nat :=
  match buildFtTrie P_ps dFt inactExt with
  | none => none
  | some ftExt => checkExtChunkAux P_ps Q_extra dFt dLbl K ftExt wins 0

/-- Pure label-freshness checker across all exterior windows (no `isSmoothBool` or `buildFtTrie`). -/
def checkExtFreshAux (dLbl : Nat) : List ExtWin → BoolTrie → Bool
  | [], _ => true
  | w :: rest, seen =>
      if !(seen.mem dLbl w.a) && !(seen.mem dLbl w.b) && !(seen.mem dLbl w.c) then
        checkExtFreshAux dLbl rest (((seen.insert dLbl w.a).insert dLbl w.b).insert dLbl w.c)
      else false

theorem checkExtChunkAux_shift (P_ps Q_extra : List Nat) (dFt dLbl K : Nat) (ftExt : QuadTrie) :
    ∀ (wins : List ExtWin) (a0 d0 out : Nat),
      checkExtChunkAux P_ps Q_extra dFt dLbl K ftExt wins a0 = some out →
      checkExtChunkAux P_ps Q_extra dFt dLbl K ftExt wins (a0 + d0) = some (out + d0)
  | [], a0, d0, out, h => by
      simp only [checkExtChunkAux, Option.some.injEq] at h ⊢
      omega
  | w :: rest, a0, d0, out, h => by
      unfold checkExtChunkAux at h ⊢
      dsimp only at h ⊢
      split at h
      · rename_i hcond
        simp only [hcond, ↓reduceIte]
        have h1 := checkExtChunkAux_shift P_ps Q_extra dFt dLbl K ftExt rest
          (a0 + (K * (w.L - w.c)) / (w.c * w.L)) d0 out h
        have heq : a0 + d0 + (K * (w.L - w.c)) / (w.c * w.L) =
            a0 + (K * (w.L - w.c)) / (w.c * w.L) + d0 := by omega
        rw [heq]
        exact h1
      · simp at h

theorem checkExtChunkAux_append (P_ps Q_extra : List Nat) (dFt dLbl K : Nat) (ftExt : QuadTrie) :
    ∀ (w1 w2 : List ExtWin) (a0 m1 m2 : Nat),
      checkExtChunkAux P_ps Q_extra dFt dLbl K ftExt w1 a0 = some m1 →
      checkExtChunkAux P_ps Q_extra dFt dLbl K ftExt w2 0 = some m2 →
      checkExtChunkAux P_ps Q_extra dFt dLbl K ftExt (w1 ++ w2) a0 = some (m1 + m2)
  | [], w2, a0, m1, m2, h1, h2 => by
      simp only [checkExtChunkAux, Option.some.injEq] at h1
      subst h1
      have hsh := checkExtChunkAux_shift P_ps Q_extra dFt dLbl K ftExt w2 0 a0 m2 h2
      simpa [Nat.zero_add, Nat.add_comm] using hsh
  | w :: rest, w2, a0, m1, m2, h1, h2 => by
      simp only [List.cons_append]
      unfold checkExtChunkAux at h1 ⊢
      dsimp only at h1 ⊢
      split at h1
      · rename_i hcond
        simp only [hcond, ↓reduceIte]
        exact checkExtChunkAux_append P_ps Q_extra dFt dLbl K ftExt rest w2 _ m1 m2 h1 h2
      · simp at h1

theorem checkExtWinsAux_of_chunk_and_fresh (P_ps Q_extra : List Nat) (dFt dLbl K : Nat) (ftExt : QuadTrie) :
    ∀ (wins : List ExtWin) (seen : BoolTrie) (acc out : Nat),
      checkExtChunkAux P_ps Q_extra dFt dLbl K ftExt wins acc = some out →
      checkExtFreshAux dLbl wins seen = true →
      checkExtWinsAux P_ps Q_extra dFt dLbl K ftExt wins seen acc = some out
  | [], _, acc, out, h1, _ => by
      simpa [checkExtChunkAux, checkExtWinsAux] using h1
  | w :: rest, seen, acc, out, h1, h2 => by
      unfold checkExtChunkAux at h1
      unfold checkExtFreshAux at h2
      unfold checkExtWinsAux
      dsimp only at h1 h2 ⊢
      split at h1
      · rename_i hok
        split at h2
        · rename_i hfr
          simp only [hok, hfr, Bool.true_and, ↓reduceIte]
          exact checkExtWinsAux_of_chunk_and_fresh P_ps Q_extra dFt dLbl K ftExt rest _ _ out h1 h2
        · simp at h2
      · simp at h1

theorem checkExtWindows_of_chunks {P_ps Q_extra : List Nat} {dFt dLbl K mass : Nat}
    {inactExt : List (Nat × Nat)} {wins : List ExtWin}
    (hFT : (buildFtTrie P_ps dFt inactExt).isSome = true)
    (hFresh : checkExtFreshAux dLbl wins .empty = true)
    (hChunk : ∀ ftExt, buildFtTrie P_ps dFt inactExt = some ftExt →
      checkExtChunkAux P_ps Q_extra dFt dLbl K ftExt wins 0 = some mass) :
    checkExtWindows P_ps Q_extra dFt dLbl K inactExt wins = some mass := by
  unfold checkExtWindows
  cases h : buildFtTrie P_ps dFt inactExt with
  | none => rw [h] at hFT; simp at hFT
  | some ftExt =>
      exact checkExtWinsAux_of_chunk_and_fresh P_ps Q_extra dFt dLbl K ftExt wins .empty 0 mass
        (hChunk ftExt h) hFresh

theorem checkExtChunkAux_of_checkExtChunk {P_ps Q_extra : List Nat} {dFt dLbl K m : Nat}
    {inactExt : List (Nat × Nat)} {wins : List ExtWin} {ftExt : QuadTrie}
    (h : checkExtChunk P_ps Q_extra dFt dLbl K inactExt wins = some m)
    (hFT : buildFtTrie P_ps dFt inactExt = some ftExt) :
    checkExtChunkAux P_ps Q_extra dFt dLbl K ftExt wins 0 = some m := by
  unfold checkExtChunk at h
  rw [hFT] at h
  exact h

end CoreExterior

end Erdos302

end
