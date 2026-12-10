import ErdosSwarm.Erdos530Gap94.GridCheck

/-!
# Packed charge decoder for the 93/100 energy certificate

Ten trial steps use the width-146 tent. The next two steps convolve once each with
the five tents combined at scale `2^32`. After resetting the cuts, `integerCost`
evaluates the original five individually floored potentials from slope2, §3.
Each digit in a packed natural number holds one node, in base `2^96`.
-/

namespace ErdosSwarm.Erdos530Gap93.CombinedDecoder

open ErdosSwarm.Erdos530Gap78 (forceN)
open ErdosSwarm.Erdos530Gap94.GridCheck
  (unit low ones place dropLanes positiveDiff allGE products)

def windows : List (Nat × Nat) := [(42, 54), (108, 99), (132, 89), (156, 332), (192, 163)]

/-- The exact denominator shared by the five tents, `1024 * lcm(42,108,132,156,192)^2`. -/
def commonDen : Nat := 3063765968879616

/-- Floor after summing the five exact coefficients at displacement `r`. -/
def combinedWeight (r : Nat) : Nat :=
  let num := windows.foldl (fun acc p =>
    acc + p.2 * (p.1 - r) * (commonDen / (1024 * p.1^2))) 0
  (num <<< 32) / commonDen

/-- A tent centered at lane 191 and its multiplier for exact division in each lane. -/
def tentTable (k weight : Nat) : Nat × Nat :=
  let den := 1024 * k^2
  (place ((ones k)^2) (192-k), weight * ((2^68 + den - 1) / den))

structure Tables where
  trial : Nat × Nat
  combined : Nat
  finalTents : List (Nat × Nat)
  deriving DecidableEq

/-- Replay uses literals checked once against this specification. -/
def tableSpec : Tables where
  trial := tentTable 146 737
  combined := Nat.rec 0 (fun l acc => forceN acc fun x =>
    x + place (combinedWeight ((l-191) + (191-l))) l) 383
  finalTents := windows.map fun p => tentTable p.1 p.2

def window (mask one c : Nat) (t : Nat × Nat) : Nat :=
  forceN (dropLanes (t.1 * c) 191 &&& mask) fun overlap =>
    ((overlap * t.2) >>> 68) &&& (one * (2^28-1))

/-- At node `j`, keep bits 32 through 50 of convolution digit `j+191`. -/
def combinedPotential (kernel one c : Nat) : Nat :=
  ((kernel * c) >>> (96*191 + 32)) &&& (one * (2^19-1))

def step (one c broad loc8 : Nat) : Nat :=
  let diag := ((287*c) >>> 10) &&& (one * (2^20-1))
  forceN (positiveDiff one (2*c + 3*unit*one) (3*(broad + diag + loc8)) (2^40-1)) fun t =>
    (t >>> 1) &&& (one * (2^39-1))

def resetCut (c cut : Nat) : Nat :=
  let pos := cut - 192
  let m := place (low 385) pos
  (c ^^^ (c &&& m)) ||| place (unit * ones 385) pos

def decode (tb : Tables) (mask one loc8 : Nat) (cuts : List Nat) : Nat :=
  forceN (Nat.rec (motive := fun _ => Nat) (unit*one)
    (fun _ prev => forceN prev fun c => step one c (window mask one c tb.trial) loc8) 10) fun c10 =>
  forceN (step one c10 (combinedPotential tb.combined one c10) loc8) fun c11 =>
  forceN (step one c11 (combinedPotential tb.combined one c11) loc8) fun c12 =>
    cuts.foldl resetCut c12

/-- The slope2 integer test on the decoded charges. `loc8` is eight times the local row
placed at the source center. A charge above the five-unit bound gives a failing sentinel. -/
def integerCost (tb : Tables) (mask one loc8 c : Nat) : Nat :=
  if allGE one (5*unit*one) c then
    forceN (tb.finalTents.foldl (fun acc t => acc + window mask one c t) 0) fun broad =>
    forceN (positiveDiff one (unit*one) (broad + loc8) (2^17-1)) fun short =>
    forceN (products one c (broad + 5*one) (2^20-1) 19) fun e =>
    forceN (products one short short (2^17-1) 17) fun s =>
      (287*e + 1024*s) % (2^96-1)
  else 2^200

def cost (tb : Tables) (n i localRow : Nat) (cuts : List Nat) : Nat :=
  forceN (low (n+1)) fun mask => forceN (ones (n+1)) fun one =>
  forceN ((if i ≥ 191 then place localRow (i-191) else dropLanes localRow (191-i)) &&& mask)
    fun loc => forceN (8*loc) fun loc8 =>
      forceN (decode tb mask one loc8 cuts) fun c => integerCost tb mask one loc8 c

/-- `⌊(n − 240 · 271/1000) · 287 · 65536²⌋` for the certified lengths `n ≥ 288`. -/
def limit (n : Nat) : Nat := (1000*n - 240*271) * 287 * unit^2 / 1000

end ErdosSwarm.Erdos530Gap93.CombinedDecoder
