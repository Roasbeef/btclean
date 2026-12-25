import BtcLean.Impl.ISA.HeapScript
import BtcLean.Impl.ISA.RV64.CoreCalling
import BtcLean.Impl.ISA.RV64.CoreSession
import BtcLean.Script.Interpreter

/-!
  # The virtual call of the signature checker on RV64

  Checked claims: none. The module states what a caller of the ECDSA
  method of a checker object needs from it.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSpend

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Script (SigVersion)

/-- The signature version as an argument. -/
def versionWord (version : SigVersion) : Word := if version = .base then 0 else 1

/-- The condition on the virtual checker call. The caller has the stack
pointer `sp` and returns to `back`. The callee takes the script object
`object` with its block, may use 65536 bytes below `sp`, and answers
`ok`. -/
def CheckerCall (p : Permissions) (H : Heap (Data p)) (lib : Library) (post : State → Prop)
    (S : Word × Nat) (base : Memory) (k need : Nat)
    (sp back object vecSig vecKey checker target : Word) (version : SigVersion)
    (code : List UInt8) (ok : Bool) : Prop :=
  ∀ u m data cap (q : Nat → Word), Calling sp q m target back u →
    u.regs 10 = checker → u.regs 11 = vecSig → u.regs 12 = vecKey → u.regs 13 = object →
    u.regs 14 = versionWord version →
    HeapWork H S base u.mem (scriptBlocks data cap) (k + need) →
    HeapScript u.mem object data cap code →
    (∀ v, CallSite sp q back v → v.regs 10 = (if ok then 1 else 0) →
      H.Keeps [(sp - 65536#64, 65536)] u.mem v.mem →
      HeapWork H S base v.mem (scriptBlocks data cap) k → Served p lib post v) →
    Served p lib post u

end BtcLean.Impl.ISA.RV64.CoreSpend
