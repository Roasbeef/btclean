import BtcLean.Impl.ISA.RV64.MultisigPaused

/-!
  # The error return of btcd's RV64 opcodeCheckMultiSig

  The opcode returns a script error when the extra item is not empty under
  NULLDUMMY and when a signature breaks a DER rule.
-/

namespace BtcLean.Impl.ISA.RV64.Multisig

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Multisig (Call)

/-- The state after the opcode has returned an error. -/
structure Failed (p : Permissions) (H : GoHeap) (I : Word → Prop) (sp : Word) (depth : Nat)
    (c : Call) (start : Memory) (cost : Nat) (t : State) : Prop where
  /-- Execution is at the return link. -/
  pc : t.pc = c.back
  /-- The caller's stack pointer is restored. -/
  stack : t.regs 2 = sp + 600
  /-- The goroutine register is unchanged. -/
  thread : t.regs 27 = c.thread
  /-- The return link in the caller's frame is unchanged. -/
  outer : readLE t.mem (sp + 600) 8 = c.outer
  /-- The returned error is not nil. -/
  some : t.regs 10 ≠ 0
  /-- The inputs have their first values. -/
  frame : GoFrame p H ⟨sp, depth, 648⟩ c.thread I start t.mem
  /-- What was taken from the heap. -/
  grown : H.Grown cost start t.mem

variable {p : Permissions} {H : GoHeap} {I : Word → Prop} {sp : Word} {depth cost more : Nat}
  {c : Call} {start : Memory} {t : State}

/-- A higher bound on the heap use. -/
theorem Failed.raise (h : Failed p H I sp depth c start cost t) (le : cost ≤ more) :
    Failed p H I sp depth c start more t :=
  { h with grown := ⟨h.grown.live, by have := h.grown.room; omega⟩ }

end BtcLean.Impl.ISA.RV64.Multisig
