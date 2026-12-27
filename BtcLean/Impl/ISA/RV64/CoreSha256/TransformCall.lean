import BtcLean.Impl.Btcd.RiscV.Heap
import BtcLean.Impl.ISA.RV64.CoreSha256.TransformCode
import BtcLean.Impl.ISA.RV64.Limit
import BtcLean.Impl.ISA.RV64.Reflect.CodeLoaded

/-!
  # A call of Core's SHA-256 block function

  The caller passes the chaining words in A0, the message in A1 and the number
  of blocks in A2.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSha256

open BtcLean.Impl.Btcd.RiscV (Word State readLE DisjointRead)

/-- The bytes that the block function can change: its frame and the chaining words. -/
def Changed (u : State) (x : Word) : Prop :=
  (x - (u.regs 2 - 640)).toNat < 640 ∨ (x - u.regs 10).toNat < 32

/-- What the caller of the block function establishes. -/
structure TransformCall (p : Permissions) (u : State) (cell guard : Word) : Prop where
  /-- Control has reached the entry. -/
  pc : u.pc = 0x661b2c
  /-- The code is loaded. -/
  loaded : transformCode.Loaded p u.mem
  /-- The return address is an instruction address. -/
  link : (u.regs 1).toNat % 2 = 0
  /-- The stack pointer is a multiple of 8. -/
  top : (u.regs 2).toNat % 8 = 0
  /-- The function may use 640 bytes below the stack pointer. -/
  frame : Span p.readable (u.regs 2 - 640) 640 ∧ Span p.writable (u.regs 2 - 640) 640
  /-- The chaining words are aligned. -/
  aligned : (u.regs 10).toNat % 8 = 0
  /-- The chaining words may be read and written. -/
  state : Span p.readable (u.regs 10) 32 ∧ Span p.writable (u.regs 10) 32
  /-- There is at least one block. -/
  some : 0 < (u.regs 12).toNat
  /-- The blocks may be read. -/
  chunk : Span p.readable (u.regs 11) (64 * (u.regs 12).toNat)
  /-- The table of global offsets has the address of the stack guard. -/
  slot : DataAccess p.readable 0xd04a98 8 ∧ readLE u.mem 0xd04a98 8 = cell
  /-- The stack guard may be read. -/
  guard : DataAccess p.readable cell 8 ∧ readLE u.mem cell 8 = guard
  /-- The frame does not overlap the other ranges. -/
  frameApart : ∀ r ∈ [(u.regs 10, 32), (u.regs 11, 64 * (u.regs 12).toNat), (0xd04a98, 8),
    (cell, 8)], DisjointRead (u.regs 2 - 640) 640 r.1 r.2
  /-- The chaining words do not overlap the other ranges. -/
  stateApart : ∀ r ∈ [(u.regs 2 - 640, 640), (u.regs 11, 64 * (u.regs 12).toNat), (0xd04a98, 8),
    (cell, 8)], DisjointRead (u.regs 10) 32 r.1 r.2

end BtcLean.Impl.ISA.RV64.CoreSha256
