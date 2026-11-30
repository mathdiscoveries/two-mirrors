/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

/-!
# Zero-Mathlib Pure-Kernel Euclidean Meander Reduction Engine (`MaxLeanMeanderEngine`)

Self-contained `Init`-only implementation of Euclidean seaweed-meander block reduction
(Panyushev / Coll–Magnant–Wang / Karnauhova–Liebscher) with exact path lengths, loop periods,
maximum-vertex tracking, and conservative minimum-vertex lower bounds.

Supports:
1. `GateState` / `gateStep`: finds the exact partner endpoint, path edge count, and excursion
   maximum from a Pell-gate cut vertex `(gIdx, gSide)`.
2. `CensusState` / `censusStep`: sweeps `[0, D_end)` for `A ∘ D` or `A ∘ B`, counting all
   equal-step `f`-cycles, tracking exact max cycle length, verifying the `max/min ≤ 47/2` ratio
   envelope, and collecting the handful of paths with `max > N`.

All equality checks use primitive `Nat.beq` / `Bool.beq` for fast pure-kernel `rfl` reduction
with zero `native_decide` and zero `set_option`.
-/

@[expose] public section

namespace TwoMirrors

/-- Sentinel upper bound strictly exceeding all vertex coordinates (`10^21 > g_25`). -/
def M_INF : Nat := 1000000000000000000000

@[inline] def mNatMin (a b : Nat) : Nat :=
  if Nat.ble a b then a else b

/-- Block stream kind for generating rainbow blocks along `ℕ`. -/
inductive StreamKind where
  | sqUp    -- square blocks increasing: size `2 * idx + 1`, next `idx + 1`
  | dblUp   -- doubled-square blocks increasing: size `4 * idx + 2`, next `idx + 1`
  | triUp   -- triangular blocks increasing: size `idx + 1`, next `idx + 1`
  | sqDown  -- square blocks decreasing (left Pell side): size `2 * idx + 1`, next `idx - 1`
  | dblDown -- doubled-square blocks decreasing (left Pell side): size `4 * idx + 2`, next `idx - 1`
  deriving DecidableEq

/-- One active rainbow block in the meander reduction front. -/
structure MBlock where
  size : Nat
  ell : Nat
  tail : Nat
  ep : Nat
  arcLo : Nat
  tailLo : Nat

def mBlockBeq (a b : MBlock) : Bool :=
  Nat.beq a.size b.size && Nat.beq a.ell b.ell && Nat.beq a.tail b.tail &&
  Nat.beq a.ep b.ep && Nat.beq a.arcLo b.arcLo && Nat.beq a.tailLo b.tailLo

def mBlockListBeq : List MBlock → List MBlock → Bool
  | [], [] => true
  | x :: xs, y :: ys => mBlockBeq x y && mBlockListBeq xs ys
  | _, _ => false

/-- Construct an unreduced initial rainbow block of size `sz` starting at position `pos`. -/
def initBlock (sz pos : Nat) : MBlock :=
  let arcLo := if Nat.ble 2 sz then pos else M_INF
  let tailLo := if Nat.beq (sz % 2) 1 then pos + sz / 2 else M_INF
  ⟨sz, 1, 0, pos + sz / 2, arcLo, tailLo⟩

/-- Size and next stream index for one pull from a `StreamKind`. -/
def streamNext (k : StreamKind) (idx : Nat) : Nat × Nat :=
  match k with
  | .sqUp => (2 * idx + 1, idx + 1)
  | .dblUp => (4 * idx + 2, idx + 1)
  | .triUp => (idx + 1, idx + 1)
  | .sqDown => (2 * idx + 1, idx - 1)
  | .dblDown => (4 * idx + 2, idx - 1)

/-- Pop the leading block from `front`, pulling from the stream if `front` is empty. -/
def popSide (k : StreamKind) (front : List MBlock) (idx pos : Nat) :
    MBlock × List MBlock × Nat × Nat :=
  match front with
  | b :: bs => (b, bs, idx, pos)
  | [] =>
    let (sz, idx') := streamNext k idx
    (initBlock sz pos, [], idx', pos + sz)

/-- Euclidean block fold when `big.size > small.size`: produces `[d]` if `r = 0`, or `[d, r]`
if `r > 0`, where `c = big.size - small.size`, `q = small.size / c`, `r = small.size % c`,
`d = c - r`. -/
def foldBlocks (big small : MBlock) : List MBlock :=
  let c := big.size - small.size
  let q := small.size / c
  let r := small.size % c
  let lx := big.ell
  let ly := small.ell
  let ell1 := (q + 1) * lx + q * ly
  let h := q / 2
  let qOdd := Nat.beq (q % 2) 1
  let d := c - r
  let dArcLo :=
    if Nat.ble 2 d then
      if Nat.beq q 0 then big.arcLo else mNatMin big.arcLo small.arcLo
    else M_INF
  let (dEp, dTail, dTailLo) :=
    if Nat.beq (d % 2) 0 then (0, 0, M_INF)
    else if qOdd then
      (small.ep, (h + 1) * lx + h * ly + small.tail,
       if Nat.beq h 0 then mNatMin big.arcLo small.tailLo
       else mNatMin big.arcLo (mNatMin small.arcLo small.tailLo))
    else
      (big.ep, h * (lx + ly) + big.tail,
       if Nat.beq h 0 then big.tailLo
       else mNatMin big.arcLo (mNatMin small.arcLo big.tailLo))
  let bd : MBlock := ⟨d, ell1, dTail, dEp, dArcLo, dTailLo⟩
  if Nat.beq r 0 then [bd]
  else
    let rArcLo := if Nat.ble 2 r then mNatMin big.arcLo small.arcLo else M_INF
    let (rEp, rTail, rTailLo) :=
      if Nat.beq (r % 2) 0 then (0, 0, M_INF)
      else if qOdd then
        (big.ep, (h + 1) * (lx + ly) + big.tail,
         mNatMin big.arcLo (mNatMin small.arcLo big.tailLo))
      else
        (small.ep, (h + 1) * lx + h * ly + small.tail,
         if Nat.beq h 0 then mNatMin big.arcLo small.tailLo
         else mNatMin big.arcLo (mNatMin small.arcLo small.tailLo))
    let br : MBlock := ⟨r, ell1 + lx + ly, rTail, rEp, rArcLo, rTailLo⟩
    [bd, br]

/-- Flip `side` if `k` is odd. -/
@[inline] def flipIfOddB (side : Bool) (k : Nat) : Bool :=
  if Nat.beq (k % 2) 1 then !side else side

/-! ### Mode 1: Gate-Partner Finder (`GateState`) -/

/-- State for finding the partner endpoint of a cut vertex `(gIdx, gSide)`.
When found, `found = some (partnerEp, partnerSide, edges, maxV)`. -/
structure GateState where
  done : Nat
  src0 : Nat
  src1 : Nat
  pos0 : Nat
  pos1 : Nat
  f0 : List MBlock
  f1 : List MBlock
  found : Option (Nat × Bool × Nat × Nat)

def optGateBeq : Option (Nat × Bool × Nat × Nat) → Option (Nat × Bool × Nat × Nat) → Bool
  | none, none => true
  | some (a1, b1, c1, d1), some (a2, b2, c2, d2) =>
    Nat.beq a1 a2 && Bool.beq b1 b2 && Nat.beq c1 c2 && Nat.beq d1 d2
  | _, _ => false

def gateStateBeq (a b : GateState) : Bool :=
  Nat.beq a.done b.done && Nat.beq a.src0 b.src0 && Nat.beq a.src1 b.src1 &&
  Nat.beq a.pos0 b.pos0 && Nat.beq a.pos1 b.pos1 &&
  mBlockListBeq a.f0 b.f0 && mBlockListBeq a.f1 b.f1 &&
  optGateBeq a.found b.found

/-- One Euclidean meander step for gate-partner finding (stops once `found` is `some`). -/
def gateStep (k0 k1 : StreamKind) (gIdx : Nat) (gSide : Bool) (st : GateState) : GateState :=
  match st.found with
  | some _ => st
  | none =>
    let (x, xs, s0, p0) := popSide k0 st.f0 st.src0 st.pos0
    let (y, ys, s1, p1) := popSide k1 st.f1 st.src1 st.pos1
    if Nat.beq x.size y.size then
      let n := x.size
      let found' :=
        if Nat.beq (n % 2) 1 then
          let xSide := flipIfOddB false x.tail
          let ySide := flipIfOddB true y.tail
          if Nat.beq x.ep gIdx && Bool.beq xSide gSide then
            some (y.ep, ySide, x.tail + y.tail, st.done + n / 2)
          else if Nat.beq y.ep gIdx && Bool.beq ySide gSide then
            some (x.ep, xSide, x.tail + y.tail, st.done + n / 2)
          else none
        else none
      ⟨st.done + n, s0, s1, p0, p1, xs, ys, found'⟩
    else if Nat.blt y.size x.size then
      ⟨st.done + y.size, s0, s1, p0, p1, foldBlocks x y ++ xs, ys, none⟩
    else
      ⟨st.done + x.size, s0, s1, p0, p1, xs, foldBlocks y x ++ ys, none⟩

def runGateSteps (k0 k1 : StreamKind) (gIdx : Nat) (gSide : Bool) :
    Nat → GateState → GateState
  | 0, st => st
  | n + 1, st => runGateSteps k0 k1 gIdx gSide n (gateStep k0 k1 gIdx gSide st)

/-- Verify a chain of `(steps, targetState)` chunks starting from `cur`. -/
def checkGateChain (k0 k1 : StreamKind) (gIdx : Nat) (gSide : Bool) :
    GateState → List (Nat × GateState) → Bool
  | _, [] => true
  | cur, (n, nxt) :: rest =>
    gateStateBeq (runGateSteps k0 k1 gIdx gSide n cur) nxt &&
    checkGateChain k0 k1 gIdx gSide nxt rest

/-! ### Mode 2: Full Cycle Census (`CensusState`) -/

/-- Record of a finished path whose maximum vertex exceeds `N`: `(ep0, ep1, edges, maxV)`. -/
structure OverPath where
  ep0 : Nat
  ep1 : Nat
  edges : Nat
  maxV : Nat

def overPathBeq (a b : OverPath) : Bool :=
  Nat.beq a.ep0 b.ep0 && Nat.beq a.ep1 b.ep1 && Nat.beq a.edges b.edges && Nat.beq a.maxV b.maxV

def overPathListBeq : List OverPath → List OverPath → Bool
  | [], [] => true
  | x :: xs, y :: ys => overPathBeq x y && overPathListBeq xs ys
  | _, _ => false

/-- State for full cycle census on `[0, N]` up to `done`. -/
structure CensusState where
  done : Nat
  src0 : Nat
  src1 : Nat
  pos0 : Nat
  pos1 : Nat
  f0 : List MBlock
  f1 : List MBlock
  eqVerts : Nat
  maxLen : Nat
  ratioOk : Bool
  noOverLoop : Bool
  overPaths : List OverPath

def censusStateBeq (a b : CensusState) : Bool :=
  Nat.beq a.done b.done && Nat.beq a.src0 b.src0 && Nat.beq a.src1 b.src1 &&
  Nat.beq a.pos0 b.pos0 && Nat.beq a.pos1 b.pos1 &&
  mBlockListBeq a.f0 b.f0 && mBlockListBeq a.f1 b.f1 &&
  Nat.beq a.eqVerts b.eqVerts && Nat.beq a.maxLen b.maxLen &&
  Bool.beq a.ratioOk b.ratioOk && Bool.beq a.noOverLoop b.noOverLoop &&
  overPathListBeq a.overPaths b.overPaths

/-- Check that every active block in `bs` has all vertices strictly above `N`. -/
def frontAbove (N : Nat) : List MBlock → Bool
  | [] => true
  | b :: bs =>
    (if Nat.ble 2 b.size then Nat.blt N b.arcLo else true) &&
    (if Nat.beq (b.size % 2) 1 then Nat.blt N b.tailLo else true) &&
    frontAbove N bs

/-- Check whether `CensusState` has separated all remaining active blocks strictly above `N`. -/
def censusSeparated (N : Nat) (st : CensusState) : Bool :=
  Nat.blt N st.done && frontAbove N st.f0 && frontAbove N st.f1

/-- One Euclidean meander step for cycle census on `[0, N]`.
When `checkRatio = true` (for `A ∘ D`), verifies that every finished cycle with `maxV ≠ 6` and
`maxV ≠ 47` has `0 < lo` and `2 * maxV < 47 * lo`. -/
def censusStep (k0 k1 : StreamKind) (N : Nat) (checkRatio : Bool) (st : CensusState) :
    CensusState :=
  let (x, xs, s0, p0) := popSide k0 st.f0 st.src0 st.pos0
  let (y, ys, s1, p1) := popSide k1 st.f1 st.src1 st.pos1
  if Nat.beq x.size y.size then
    let n := x.size
    let hasLoops := Nat.ble 2 n
    let hasPath := Nat.beq (n % 2) 1
    let loopLen := (x.ell + y.ell) / 2
    let loopMax := st.done + n - 1
    let loopLo := mNatMin x.arcLo y.arcLo
    let pathLen := x.tail + y.tail + 1
    let pathMax := st.done + n / 2
    let pathLo := mNatMin x.tailLo y.tailLo
    let maxL1 := if hasLoops && Nat.blt st.maxLen loopLen then loopLen else st.maxLen
    let maxL2 := if hasPath && Nat.blt maxL1 pathLen then pathLen else maxL1
    let rOk1 :=
      if checkRatio && hasLoops then
        st.ratioOk && Nat.blt 0 loopLo && Nat.blt (2 * loopMax) (47 * loopLo)
      else st.ratioOk
    let rOk2 :=
      if checkRatio && hasPath then
        rOk1 && (Nat.beq pathMax 6 || Nat.beq pathMax 47 ||
          (Nat.blt 0 pathLo && Nat.blt (2 * pathMax) (47 * pathLo)))
      else rOk1
    let noOverL :=
      if hasLoops then st.noOverLoop && Nat.ble loopMax N else st.noOverLoop
    let overP :=
      if hasPath && Nat.blt N pathMax then
        ⟨x.ep, y.ep, x.tail + y.tail, pathMax⟩ :: st.overPaths
      else st.overPaths
    ⟨st.done + n, s0, s1, p0, p1, xs, ys, st.eqVerts + n, maxL2, rOk2, noOverL, overP⟩
  else if Nat.blt y.size x.size then
    ⟨st.done + y.size, s0, s1, p0, p1, foldBlocks x y ++ xs, ys,
     st.eqVerts, st.maxLen, st.ratioOk, st.noOverLoop, st.overPaths⟩
  else
    ⟨st.done + x.size, s0, s1, p0, p1, xs, foldBlocks y x ++ ys,
     st.eqVerts, st.maxLen, st.ratioOk, st.noOverLoop, st.overPaths⟩

def runCensusSteps (k0 k1 : StreamKind) (N : Nat) (checkRatio : Bool) :
    Nat → CensusState → CensusState
  | 0, st => st
  | n + 1, st => runCensusSteps k0 k1 N checkRatio n (censusStep k0 k1 N checkRatio st)

/-- Verify a chain of `(steps, targetState)` census chunks starting from `cur`. -/
def checkCensusChain (k0 k1 : StreamKind) (N : Nat) (checkRatio : Bool) :
    CensusState → List (Nat × CensusState) → Bool
  | _, [] => true
  | cur, (n, nxt) :: rest =>
    censusStateBeq (runCensusSteps k0 k1 N checkRatio n cur) nxt &&
    checkCensusChain k0 k1 N checkRatio nxt rest

end TwoMirrors
