import BtcLean.Impl.ISA.RV64.Chain.Go.Big
import BtcLean.Impl.ISA.X86.Chain.Go.Program

/-!
  # The arguments of `fmt.Sprintf`

  The error messages of btcd print values of a few types. An argument has two
  words: the address of the type and the address of the value. `Sprintf` reads
  the value, so it needs a valid one. The addresses of the types are those of
  the linked binary.
-/

namespace BtcLean.Impl.ISA.X86.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Big)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The types `uint8`, `int16`, `uint16`, `int32`, `uint32`, `int64`, `uint64`,
`int`, `uint` and `float64` with their sizes. -/
def numberTypes : List (Word × Nat) :=
  [(0x9c8d00#64, 1), (0x9c8d40#64, 2), (0x9c8d80#64, 2), (0x9c8dc0#64, 4), (0x9c8e00#64, 4),
    (0x9c8e40#64, 8), (0x9c8e80#64, 8), (0x9c8ec0#64, 8), (0x9c8f00#64, 8),
    (0x9c9040#64, 8)]

/-- `Sprintf` can print the value at `p` with the type at `t`. The memory of
the value lies in the ranges `l`. -/
inductive Printable (G : Program) (m : Memory) (l : List (Word × Nat)) (p : Word) : Word → Prop
  /-- A number. -/
  | number (t : Word) (n : Nat) (kind : (t, n) ∈ numberTypes) (shown : Shown (reads G.p) n (p, n))
    (use : Covered [(p, n)] l) : Printable G m l p t
  /-- A hash. -/
  | hash (shown : Shown (reads G.p) 1 (p, 32)) (use : Covered [(p, 32)] l) :
    Printable G m l p 0xa0a820#64
  /-- A pointer to a hash. Its method `String` writes the hash in hexadecimal. -/
  | hashPointer (shown : Shown (reads G.p) 1 (p, 32)) (use : Covered [(p, 32)] l) :
    Printable G m l p 0xa47780#64
  /-- A slice of bytes. -/
  | bytes (d : Word) (n : Nat) (shown : Shown (reads G.p) 8 (p, 24)) (ptr : readLE m p 8 = d)
    (size : readLE m (p + 8#64) 8 = BitVec.ofNat 64 n) (small : n ≤ 4096)
    (data : Shown (reads G.p) 1 (d, n)) (use : Covered [(p, 24), (d, n)] l) :
    Printable G m l p 0x9bf900#64
  /-- A string. -/
  | text (d : Word) (n : Nat) (shown : Shown (reads G.p) 8 (p, 16)) (ptr : readLE m p 8 = d)
    (size : readLE m (p + 8#64) 8 = BitVec.ofNat 64 n) (small : n ≤ 4096)
    (bytes : Shown (reads G.p) 1 (d, n)) (use : Covered [(p, 16), (d, n)] l) :
    Printable G m l p 0x9c8c80#64
  /-- A time in UTC or in the local time zone. -/
  | time (shown : Shown (reads G.p) 8 (p, 24)) (zone : readLE m (p + 16#64) 8 = 0#64 ∨
      readLE m (p + 16#64) 8 = 0xfb3c00#64) (use : Covered [(p, 24)] l) :
    Printable G m l p 0xaa25c0#64
  /-- A pointer to a big integer. -/
  | big (d : Word) (len cap : Nat) (z : Int) (shown : Shown (reads G.p) 8 (p, 32))
    (words : Shown (reads G.p) 8 (d, 8 * cap)) (value : Big m p d len cap z) (few : cap ≤ 64)
    (use : Covered [(p, 32), (d, 8 * cap)] l) : Printable G m l p 0xaa6140#64
  /-- The state of a deployment. Its method `String` gives its name. -/
  | state (shown : Shown (reads G.p) 1 (p, 1)) (use : Covered [(p, 1)] l) :
    Printable G m l p 0x9e0100#64

end BtcLean.Impl.ISA.X86.Go
