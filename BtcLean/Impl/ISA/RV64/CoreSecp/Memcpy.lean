import BtcLean.Impl.ISA.RV64.CoreSecp.Code
import BtcLean.Impl.ISA.RV64.Tape.Generate

/-!
  # The memory functions of the C library

  Core calls `memcpy` and `memset` of the C library. They are not parts of the linked binary.
  A call may use 4096 bytes of the stack, as their contract in the spend theorems allows.

  Checked claims:
  * The interfaces of calls that copy 32 or 64 bytes and of a call that fills 64 bytes.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSecp

open BtcLean.Impl.ISA.RV64.Tape BtcLean.Impl.ISA.Tape

/-- A call of `memcpy` with 64 bytes. The register of the destination keeps its contents, because
`memcpy` returns the destination. -/
def copy64 : Callee where
  entry := 0x60d60
  number := 51
  objects := [{ reg := 10, words := 8, align := 1, read := false, written := true },
    { reg := 11, words := 8, align := 1, read := true, written := false }]
  scalars := [12]
  fixed := [(12, 64)]
  sp := 2
  frame := 512
  result := none
  kept := 10 :: saved

/-- A call of `memcpy` with 32 bytes. -/
def copy32 : Callee where
  entry := 0x60d60
  number := 53
  objects := [{ reg := 10, words := 4, align := 1, read := false, written := true },
    { reg := 11, words := 4, align := 1, read := true, written := false }]
  scalars := [12]
  fixed := [(12, 32)]
  sp := 2
  frame := 512
  result := none
  kept := 10 :: saved

/-- A call of `memset` with 64 bytes. -/
def fill64 : Callee where
  entry := 0x60ea0
  number := 52
  objects := [{ reg := 10, words := 8, align := 1, read := false, written := true }]
  scalars := [11, 12]
  fixed := [(12, 64)]
  sp := 2
  frame := 512
  result := none
  kept := 10 :: saved

end BtcLean.Impl.ISA.RV64.CoreSecp
