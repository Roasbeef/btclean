import BtcLean.Impl.ISA.X86.GoEnter

/-!
  # Contracts for functions of the Go runtime on x86-64

  A contract for a function of the runtime states what its caller establishes
  and what the caller knows after the return. The stack, the code and the heap
  are the same for all of them, so this module collects those parts.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)

/-- The library serves the function `f`, entered with the arguments `args`. The
caller has `slots` bytes of its own from the stack pointer on, the return
address included. The function needs `d` bytes of stack and at most `fee` from
the heap. After its return the caller has its stack pointer back and knows
`result`. -/
def Asks (p : Permissions) (lib : Library) (H : GoHeap) (d fee slots : Nat)
    (f : Word × Array (BitVec 8)) (args : State → Prop) (result : State → State → Prop) : Prop :=
  ∀ (I : Word → Prop) (start : Memory) (s : State), GoEnter p H d slots f.1 f.2 I start s →
    args s → fee ≤ H.room s.mem → Answers lib s fun t => Back s t ∧ result s t

/-- The function changes the listed ranges and takes at most `fee` from the
heap. Apart from them it may change only what the runtime may change. -/
def Spares (p : Permissions) (H : GoHeap) (fee : Nat) (rs : Word → List (Word × Nat))
    (s t : State) : Prop := GoEffect p writerAssert H (s.regs 4) (rs (s.regs 4)) fee s.mem t.mem

end BtcLean.Impl.ISA.X86
