import BtcLean.Impl.ISA.RV64.ExecuteDerBody
import BtcLean.Impl.ISA.RV64.ExecuteDerBox
import BtcLean.Impl.ISA.RV64.ExecuteDerReject
import BtcLean.Impl.ISA.RV64.ExecuteDerReturn
import BtcLean.Impl.ISA.RV64.ParseEnv
import BtcLean.Script.Spend.Reconcile

/-!
  # The entry of the RV64 encoding checks

  Both checks take one byte slice: the signature without its hash type, or the
  key.
-/

namespace BtcLean.Impl.ISA.RV64.SigParse

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend (DerFailure ErrorAt)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {a : StackArea} {thread vm back ptr : Word}
  {flags : Script.Flags} {m heap : Memory} {spent : Nat} {sig : List UInt8} {s t : State}

/-- The registers at the entry of either check. The slice is the signature
without its hash type, or the key. -/
structure Asked (base : Word) (a : StackArea) (thread vm back ptr : Word) (size : Nat)
    (s : State) : Prop where
  /-- Execution is at the first instruction. -/
  pc : s.pc = base
  /-- The return link. -/
  link : s.regs 1 = back
  /-- The link is even. -/
  even : back &&& ~~~1 = back
  /-- The caller's stack pointer. -/
  stack : s.regs 2 = a.sp + 48
  /-- The goroutine. -/
  goroutine : s.regs 27 = thread
  /-- The engine. -/
  engine : s.regs 10 = vm
  /-- The slice. -/
  slice : s.regs 11 = ptr ∧ s.regs 12 = word size

end BtcLean.Impl.ISA.RV64.SigParse
