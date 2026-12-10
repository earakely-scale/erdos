import ErdosSwarm.Erdos530Gap78.GridCheck

/-!
# Packed integer replay for the G1a certificate of the 0.94 plan (Erdős #530)

The Boolean checker of `experiments/erdos530/grid-certificate-94/Packed.lean`, copied here
with only the namespace changed (from `Grid94Replay`). Brief G1b proves it sound
(`GridSound.lean`), and brief G1c replays the certificate shards against it with
`decide +kernel`. The little-endian base is `2^96`: each digit holds one node or one shift.
-/

namespace ErdosSwarm.Erdos530Gap94.GridCheck

open ErdosSwarm.Erdos530Gap78 (forceN)

def radix : Nat := 2^96
def den : Nat := 16*186^2
def unit : Nat := 65536
def pDen : Nat := den*82^2

def low (size : Nat) : Nat := (1 <<< (96*size)) - 1
def ones (size : Nat) : Nat := low size / (radix-1)
def place (x i : Nat) : Nat := x <<< (96*i)
def dropLanes (x i : Nat) : Nat := x >>> (96*i)

/-- A table spans offsets -185 through 185. -/
def centered (table i mask : Nat) : Nat :=
  dropLanes (place table i) 185 &&& mask

structure Shapes where
  kernel : Nat
  transferShape : Nat
  transferSq : Nat
  pulse : Nat
  pulseRev : Nat
  pulseSq : Nat
  pulseRevSq : Nat

structure Profiles where
  left : Nat
  right : Nat
  center : Nat
  merged : Nat → Nat

/-- Independent saturated subtraction in each lane, retaining the low bits
selected by digitMask. Inputs are below the guard bit in every lane. -/
def positiveDiff (one x y digitMask : Nat) : Nat :=
  forceN ((one <<< 95) + x - y) fun t =>
    t &&& (((t >>> 95) &&& one) * digitMask)

def initial (p : Profiles) (n mid mask one : Nat) : Nat :=
  let right := place p.right (n-288)
  let endOnes := ones 289
  let rightOnes := place endOnes (n-288)
  let combine := fun (parts domains : Nat) =>
    positiveDiff one (unit*one + right + parts) (unit*(rightOnes+domains)) (2^22-1)
  if mid < 192 then
    let anchor := mid / 16
    combine (p.merged anchor &&& mask) (ones (min (n+1) (16*anchor+289)))
  else
    let c := dropLanes (place p.center mid) 288 &&& mask
    let cOnes := dropLanes (place (ones 577) mid) 288 &&& mask
    combine (p.left + c) (endOnes + cOnes)

def farLocal (sh : Shapes) (lo hi mid mask : Nat) : Nat :=
  let scalar := 160*unit*(81-hi)^2 / 82^2
  forceN (160*unit*sh.kernel + (11*scalar)*sh.transferShape) fun stencil =>
  forceN (low (mid+1)) fun left =>
    (centered stencil hi left) ||| (centered stencil lo (mask-left))

def nearShape (table top lo hi mask : Nat) : Nat :=
  (centered table lo (low lo)) ||| (top*(ones (hi+1) - ones lo)) |||
    (centered table hi (mask-low (hi+1)))

def potential (kernel mask c : Nat) : Nat := dropLanes (kernel*c) 185 &&& mask

def refine (kernel mask one localTerm start steps : Nat) : Nat :=
  forceN ((den*unit+2^18)*one) fun offset =>
  forceN (one*(2^22-1)) fun valid =>
    Nat.rec start (fun _ prev => forceN prev fun c =>
      (positiveDiff one ((c <<< 19)+offset) (potential kernel mask c + localTerm)
        (2^70-1) >>> 19) &&& valid) steps

/-- A zero cut code denotes the absence of that cut. -/
def resetCut (cut c : Nat) : Nat :=
  if cut == 0 then c else
    let pos := cut-372
    let mask := place (low 745) pos
    (c ^^^ (c &&& mask)) ||| place (unit * ones 745) pos

def repair (sh : Shapes) (mask one localTerm c cut1 cut2 : Nat) : Nat :=
  forceN (resetCut cut2 (resetCut cut1 c)) fun base =>
  forceN (positiveDiff one (den*unit*one) (potential sh.kernel mask base + localTerm)
    (2^40-1)) fun deficit =>
  let reciprocal := (2^40 + 175026-1)/175026
  base + (((deficit*reciprocal + (2^40-1)*one) >>> 40) &&& (one*(2^22-1)))

def goodCut (n lo hi cut c : Nat) : Bool :=
  if cut == 0 then true else
    decide (lo = hi ∧ 372 ≤ cut ∧ cut+372 ≤ n ∧
      (cut+372 ≤ lo ∨ hi+372 ≤ cut)) &&
      ((dropLanes c (cut-186) &&& low 373) == unit*ones 373)

/-- Digitwise product when x uses at most bits bits and y fits in yMask. -/
def products (one x y yMask bits : Nat) : Nat :=
  Nat.rec 0 (fun i acc =>
    Nat.add acc (Nat.shiftLeft (Nat.land y (Nat.mul (Nat.land (Nat.shiftRight x i) one) yMask)) i))
    bits

def allGE (one x y : Nat) : Bool :=
  forceN (one <<< 95) fun guard => (((guard+x-y) &&& guard) == guard)

def priceOK (sh : Shapes) (n lo hi mask one c energy : Nat) : Bool :=
  let eDen := 320*den*unit^2
  let sDen := unit*pDen^2
  let full := 1000*n*den*unit^2
  forceN (1000*energy+243*eDen) fun fixed =>
  decide (fixed < full) &&
  let budget := ((full-fixed)*sDen - 1) / (1000*eDen)
  forceN (nearShape sh.transferShape 79 lo hi mask) fun near =>
  let linear := 11 * products one near c (2^19-1) 7
  let square := 121 * nearShape sh.transferSq (79^2) lo hi mask
  let env := sh.pulse + place sh.pulseRev (n-81)
  let envSq := sh.pulseSq + place sh.pulseRevSq (n-81)
  let prices := pDen*linear*env + (256*unit)*square*envSq
  forceN (ones (2*n+3)) fun total =>
    allGE total (budget*total) prices

def check (sh : Shapes) (p : Profiles) (n lo hi steps cut1 cut2 : Nat) : Bool :=
  decide (320 ≤ n ∧ n ≤ 3720 ∧ lo ≤ hi ∧ 2*hi ≤ n ∧ n-lo ≤ 1860) &&
  forceN (low (n+1)) fun mask => forceN (ones (n+1)) fun one =>
  forceN ((lo+hi)/2) fun mid => forceN (farLocal sh lo hi mid mask) fun localTerm =>
  forceN (initial p n mid mask one) fun start =>
  forceN (refine sh.kernel mask one localTerm start steps) fun proposal =>
  forceN (repair sh mask one localTerm proposal cut1 cut2) fun c =>
  allGE one (4*unit*one) c && goodCut n lo hi cut1 c && goodCut n lo hi cut2 c &&
  forceN (potential sh.kernel mask c) fun pot =>
  allGE one (pot+localTerm) (den*unit*one) &&
  forceN ((products one c pot (2^39-1) 19) % (radix-1)) fun energy =>
    priceOK sh n lo hi mask one c energy

/-- A 36-bit record packs n (12 bits), lo (11), block width minus one
(5), refinement steps (6), and the midpoint cut mode (2).
Checking the empty tail detects an extra record. -/
def replay (sh : Shapes) (p : Profiles) (count codes : Nat) : Bool :=
  Nat.rec (motive := fun _ => Nat → Bool) (fun rest => rest == 0) (fun _ next rest =>
    forceN (rest &&& (2^36-1)) fun code =>
    let n := code &&& 4095
    let lo := (code >>> 12) &&& 2047
    let hi := lo + ((code >>> 23) &&& 31)
    let steps := (code >>> 28) &&& 63
    let mode := code >>> 34
    let right := if mode == 0 then 0 else lo + (n-lo)/2
    let left := if mode == 2 then lo/2 else 0
    decide (mode ≤ 2) && check sh p n lo hi steps right left &&
      forceN (rest >>> 36) next) count codes

end ErdosSwarm.Erdos530Gap94.GridCheck
