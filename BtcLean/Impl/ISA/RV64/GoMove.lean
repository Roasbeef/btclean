import BtcLean.Impl.ISA.LegacyBuffer
import BtcLean.Impl.ISA.LegacyImages
import BtcLean.Impl.ISA.RV64.Served

/-!
  # The Go byte move called from RV64 code

  runtime.memmove copies a range of bytes and returns to its link. It uses no
  stack. Its own instructions stay outside the proof. A caller must show that
  the source can be read and the destination can be written.

  Checked claims:
  * A library that serves the move leads from the call to the return with
    exactly the requested bytes changed.
  * A library with this service exists, so the contract is not vacuous.
-/

namespace BtcLean.Impl.ISA.RV64

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages

/-- The entry condition of the move: destination, source and length are in
registers 10, 11 and 12. -/
structure MoveCall (p : Permissions) (s : State) : Prop where
  /-- Execution is at the linked entry. -/
  pc : s.pc = btcdRV64MemmoveBase
  /-- The entry bytes are loaded. -/
  loaded : Mapped btcdRV64MemmoveBase btcdRV64Memmove s.mem
  /-- The return address is even. -/
  even : s.regs 1 &&& ~~~1 = s.regs 1
  /-- The whole source can be read. -/
  read : Span p.readable (s.regs 11) (s.regs 12).toNat
  /-- The whole destination can be written. -/
  write : Span p.writable (s.regs 10) (s.regs 12).toNat

/-- The return of the move. Only the stack pointer and the goroutine
register are known to survive. -/
structure MoveReply (s t : State) : Prop where
  /-- Execution resumes at the link. -/
  pc : t.pc = s.regs 1
  /-- The stack pointer is unchanged. -/
  stack : t.regs 2 = s.regs 2
  /-- The goroutine register is unchanged. -/
  thread : t.regs 27 = s.regs 27
  /-- The destination holds the old source bytes. -/
  mem : t.mem = LegacyBuffer.move s.mem (s.regs 10) (s.regs 11) (s.regs 12)

/-- The library serves every admitted move. -/
structure Moves (p : Permissions) (lib : Library) : Prop where
  /-- An admitted call may be made. -/
  ready : ∀ s, MoveCall p s → lib.ready s
  /-- It has a reply. -/
  some : ∀ s, MoveCall p s → ∃ t, lib.reply s t
  /-- Every reply is a return of the move. -/
  effect : ∀ s t, MoveCall p s → lib.reply s t → MoveReply s t

variable {p : Permissions} {lib : Library} {post : State → Prop} {s : State}

/-- A run continues from every return of the move. -/
theorem Moves.run (moves : Moves p lib) (call : MoveCall p s)
    (next : ∀ t, MoveReply s t → Served p lib post t) : Served p lib post s :=
  .call (moves.ready s call) (moves.some s call) fun t reply => next t (moves.effect s t call reply)

/-- The library that serves the move alone. -/
def moveLibrary (p : Permissions) : Library where
  ready := MoveCall p
  reply := MoveReply

/-- The move library meets the contract. -/
theorem moveLibrary_moves (p : Permissions) : Moves p (moveLibrary p) where
  ready _ call := call
  some s _ := ⟨⟨s.regs 1, s.regs, LegacyBuffer.move s.mem (s.regs 10) (s.regs 11) (s.regs 12)⟩,
    rfl, rfl, rfl, rfl⟩
  effect _ _ _ reply := reply

end BtcLean.Impl.ISA.RV64
