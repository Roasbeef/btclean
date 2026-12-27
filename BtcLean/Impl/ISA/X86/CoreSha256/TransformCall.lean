import BtcLean.Impl.ISA.X86.CoreSha256.TransformCode
import BtcLean.Impl.ISA.X86.Reflect.Run
import BtcLean.Impl.ISA.X86.Wide.Call

/-!
  # A call of Core's SHA-256 block function on x86-64

  The caller passes the chaining words in RDI, the message in RSI and the
  number of blocks in RDX.
-/

namespace BtcLean.Impl.ISA.X86.CoreSha256

open BtcLean.Impl.Btcd.RiscV (Word readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open Wide (reads writes user Canonical Forward)

/-- The ranges that the block function can change: its frame and the chaining words. -/
def transformWrites (u : State) : List (Word × Nat) := [(u.regs 4 - 200, 200), (u.regs 7, 32)]

/-- What the caller of the block function establishes. -/
structure TransformCall (p : Permissions) (u : State) : Prop where
  /-- Control has reached the entry. -/
  pc : u.pc = BitVec.ofNat 64 transformCode.base
  /-- The code is loaded. -/
  loaded : transformCode.Loaded (user p) u.mem
  /-- The return address is on the stack. -/
  back : Span (reads p) (u.regs 4) 8 ∧ Canonical (readLE u.mem (u.regs 4) 8)
  /-- The direction flag is clear. -/
  forward : Forward u.regs
  /-- The function may use 200 bytes below the return address. -/
  frame : Span (reads p) (u.regs 4 - 200) 200 ∧ Span (writes p) (u.regs 4 - 200) 200
  /-- The chaining words may be read and written. -/
  state : Span (reads p) (u.regs 7) 32 ∧ Span (writes p) (u.regs 7) 32
  /-- There is at least one block. -/
  some : 0 < (u.regs 2).toNat
  /-- The blocks may be read. -/
  chunk : Span (reads p) (u.regs 6) (64 * (u.regs 2).toNat)
  /-- The stack guard may be read. -/
  guard : Span (reads p) (u.fsBase + 0x28) 8
  /-- The frame does not overlap the other ranges. -/
  frameApart : ∀ r ∈ [(u.regs 7, 32), (u.regs 6, 64 * (u.regs 2).toNat), (u.fsBase + 0x28, 8)],
    DisjointRead (u.regs 4 - 200) 200 r.1 r.2
  /-- The chaining words do not overlap the other ranges. -/
  stateApart : ∀ r ∈ [(u.regs 4, 8), (u.regs 6, 64 * (u.regs 2).toNat), (u.fsBase + 0x28, 8)],
    DisjointRead (u.regs 7) 32 r.1 r.2

end BtcLean.Impl.ISA.X86.CoreSha256
