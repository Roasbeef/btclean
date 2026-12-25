import BtcLean.Impl.ISA.RV64.Access

/-!
  # The entry to an RV64 library function

  The caller has an aligned stack and its return address in RA. The
  function may use a given number of bytes below the stack pointer.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSpend

open BtcLean.Impl.Btcd.RiscV (Word State)

/-- The conditions of the calling convention at a function entry with
`depth` bytes of stack. -/
structure AbiEntry (p : Permissions) (depth : Nat) (s : State) : Prop where
  /-- The stack pointer has the alignment of the calling convention. -/
  aligned : (s.regs 2).toNat % 16 = 0
  /-- The return address is an instruction address. -/
  link : (s.regs 1).toNat % 2 = 0
  /-- The function may use the stack below the stack pointer. -/
  scratch : Span p.readable (s.regs 2 - BitVec.ofNat 64 depth) depth ∧
    Span p.writable (s.regs 2 - BitVec.ofNat 64 depth) depth

end BtcLean.Impl.ISA.RV64.CoreSpend
