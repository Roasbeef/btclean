import BtcLean.Impl.ISA.X86.VerifyUnlockShaCall

/-!
  # The live x86-64 context at the constructor call

  Only the 104-byte context and the eight-byte return address
  have changed since the handler selected SHA-256. The verifier's
  stack and the result allocation are disjoint from both writes.

  Checked claims:
  * The signature, key and copied key survive the call.
  * The result is still zero and the remaining script is intact.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Core.SplitScript (src)
open Core.SequencePool (headers Earlier)
open Core.StackItems (withItems Items)
open VerifyWitness (sp low)

set_option maxRecDepth 65536

variable {sig pk hash tail signature key : List UInt8} {tokens : List Script.Token}
  {m : Memory} {items : Items} {old stop ptr address : Word} {count : Nat} {v : State}

open Core.SequencePool (reader)
open Core.StackItems (withRegion)
open BtcLean.Impl.ISA.RV64 (Span)

variable {array fresh : Word} {t u call out last ctor : State}

/-- The caller's outer header, the occupied slots and their
payloads retain the exact contents from before the clear. -/
theorem stackAtConstructor
    (stack : MainStack permissions live last.mem sp array count items)
    (invoked : Eval.Hash.Constructor permissions 0 sp last ctor) :
    MainStack permissions live ctor.mem sp array count items := by
  have below : DisjointRead (sp - 8) 8 (sp + 1984#64) 24 :=
    separate (by decide) (by decide) (by decide)
  have gap : DisjointRead (sp + 1488#64) 104 (sp + 1984#64) 24 :=
    separate (by decide) (by decide) (by decide)
  apply stack.after (stack.header.after fun i hi =>
    invoked.readAt (below.field i 8 hi) (gap.field i 8 hi))
  intro a n away
  exact invoked.readAt (away _ _ (held (by decide))) (away _ _ (held (by decide)))

/-- The digest allocation and its three bounds remain initialized. -/
theorem digestAtConstructor
    (space : StackCopy.DataAllocation
      (withRegion (withItems live items) array 96) permissions (reader 20) 20)
    (ready : Eval.Hash.Ready permissions coreAMD64EvalScriptBase sp (reader 20) out last)
    (invoked : Eval.Hash.Constructor permissions 0 sp last ctor) :
    Core.Output.Header ctor.mem (sp + 960#64) (reader 20) (reader 20 + 20) (reader 20 + 20) ∧
      ∀ i : Nat, i < 20 → ctor.mem (reader 20 + word i) = 0 := by
  have below := (Eval.Payload.spareLink sp).field 960 24 (by decide)
  have gap : DisjointRead (sp + 1488#64) 104 (sp + 960#64) 24 :=
    separate (by decide) (by decide) (by decide)
  refine ⟨ready.result.after fun i hi =>
    invoked.readAt (below.field i 8 hi) (gap.field i 8 hi), ?_⟩
  intro i hi
  exact (invoked.byte (bufferAway space (held (by decide))).flip
    (bufferAway space (held (by decide))).flip hi).trans (ready.bytes i hi)

/-- The checked CALL preserves the remaining 23 locking bytes. -/
theorem scriptAtConstructor (size : tail.length = 23)
    (view : Core.ScriptRange last.mem (data + 2) (data + 25) tail)
    (invoked : Eval.Hash.Constructor permissions 0 sp last ctor) :
    Core.ScriptRange ctor.mem (data + 2) (data + 25) tail := by
  apply view.after
  have below : DisjointRead (sp - 8) 8 (data + 2) tail.length := by
    rw [size]
    exact separate (by decide) (by decide) (by decide)
  have gap : DisjointRead (sp + 1488#64) 104 (data + 2) tail.length := by
    rw [size]
    exact separate (by decide) (by decide) (by decide)
  exact fun _ hi => invoked.byte below gap hi

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
