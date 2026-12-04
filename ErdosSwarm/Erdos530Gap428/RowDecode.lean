import ErdosSwarm.Erdos530Gap428.RowCheck

/-!
# Unpacking the stored charges of one cell of the 1/135 row of Erdős #530

The charges of a cell are stored as a quantum `q`, the second differences of
the charges divided by `q` in 2-bit fields (values `-1, …, 2`), and a short
list of additive corrections (12-bit node, 20-bit value with offset `2¹⁹`).
`decode` moves the fields to 96-bit digits in twelve mask rounds, adds the
corrections, and takes two prefix sums by multiplying with a repunit.
Nothing is proved about `decode`: `rowCheck` tests its value.
-/

namespace ErdosSwarm.Erdos530Gap428

open Packed

/-- Move the upper half of every block of `2 S` fields up to its 96-bit position. -/
def spreadStep (x S : ℕ) : ℕ :=
  force x fun x =>
    x + (x &&& ((2 ^ (2 * S) - 1) * 2 ^ (2 * S) *
      ((2 ^ (96 * 4096) - 1) / (2 ^ (192 * S) - 1)))) * (2 ^ (94 * S) - 1)

/-- Move 4,096 fields of 2 bits to digits of 96 bits. -/
def spread (x : ℕ) : ℕ :=
  spreadStep (spreadStep (spreadStep (spreadStep (spreadStep (spreadStep (spreadStep (spreadStep
    (spreadStep (spreadStep (spreadStep (spreadStep x 2048) 1024) 512) 256) 128) 64) 32) 16) 8)
    4) 2) 1

/-- The values of the first `m` corrections at their nodes. -/
def escSum (m E : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0
    (fun k ih => (((E >>> (32 * k)) &&& 1048575) <<<
      (96 * ((E >>> (32 * k + 20)) &&& 4095))) + ih) m

/-- The offsets of the first `m` corrections at their nodes. -/
def escOff (m E : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0
    (fun k ih => (524288 <<< (96 * ((E >>> (32 * k + 20)) &&& 4095))) + ih) m

/-- The packed charges from the quantum `q`, the 2-bit fields `D` and `m` corrections `E`. -/
def decode (q m D E : ℕ) : ℕ :=
  force E fun E => force (ones 3782) fun r =>
    force (spread D + escSum m E) fun pos => force (r + escOff m E) fun neg =>
      q * ((pos * r % 2 ^ (96 * 3782)) * r % 2 ^ (96 * 3782) -
        (neg * r % 2 ^ (96 * 3782)) * r % 2 ^ (96 * 3782))

end ErdosSwarm.Erdos530Gap428
