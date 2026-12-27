import BtcLean.Impl.ISA.RV64.WitnessStartAsked
import BtcLean.Impl.ISA.RV64.WitnessStartListed

/-!
  # verifyWitnessProgram has a longer list of scripts on RV64
-/

namespace BtcLean.Impl.ISA.RV64.WitnessStart

open BtcLean.Impl.Btcd.RiscV (State Word)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The function calls setStack for the first `n` items of the witness. The list of
scripts has the new entry. -/
structure Relisted (A : Ask) (q : ListSite) (J : Word → Prop) (cost n : Nat) (script : List UInt8)
    (arr : Word) (capacity : Nat) (text : Word) (size : Nat) (t : State) : Prop where
  /-- The entry of setStack. -/
  pc : t.pc = btcdRV64SetStackBase
  /-- The return address. -/
  ret : t.regs 1 = verify + word q.done
  /-- The stack pointer. -/
  stack : t.regs 2 = A.f
  /-- The goroutine. -/
  thread : t.regs 27 = A.G.g
  /-- The main stack and the items. -/
  args : t.regs 10 = A.G.vm + 288 ∧ t.regs 11 = A.wit ∧ t.regs 12 = word n
  /-- The memory. -/
  phase : Handler.Phase A.G J A.f A.d 384 32 A.own [] A.G.start cost A.words t.mem
  /-- The new entry is a new input. -/
  row : Span J (StackPush.slot arr A.count) 24
  /-- The list. -/
  listed : Listed A.G J A.table A.count script arr capacity text size t.mem

end BtcLean.Impl.ISA.RV64.WitnessStart
