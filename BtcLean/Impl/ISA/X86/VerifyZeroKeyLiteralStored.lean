import BtcLean.Impl.ISA.X86.VerifyZeroKeyLiteralEffects
import BtcLean.Impl.ISA.X86.VerifyUnlockLiteralStored

/-!
  # The null slot survives the commitment insertion

  The signature stays in the first slot. The empty key occupies the
  second slot and owns no bytes.

  Checked claims:
  * The fourth slot owns the literal and the reader remains separate.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Core.SplitScript (src)
open Core.SequencePool (headers Earlier)
open Core.StackItems (withItems Items)
open VerifyWitness (sp low)

set_option maxRecDepth 65536

variable {sig pk hash tail signature : List UInt8} {tokens : List Script.Token}
  {m : Memory} {items : Items} {old stop ptr address : Word} {count : Nat} {v : State}

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.TokenizerImages
open Core.SequencePool (reader payload)
open Core.StackItems (withRegion)
open Eval.Payload.Sequence (occupied)

variable {array fresh : Word} {last ctor back call done ripemd fin result ended : State}
  {scratch heap : Memory} {r : Nat → Word} {a : Word} {n : Nat}

open Eval.Payload (SpareInputs SpareStack SpareCalls SpareReady withBuffer spareLive)
open Eval.Payload.Sequence (inserting spareKept)
open StackCopy (DataAllocation)

variable {loop ready copied placed : State} {dst : Word}

open Eval.Payload.Sequence (Stack keepSpan)
open Core.StackItems (headersOfReads)

/-- Four items now occupy the same header array. Their nonempty payloads
remain separate from the reader and the interpreter frame. -/
theorem storedZeroKeyLiteral [supplied : Core.CallerMemory (BitVec 64)]
    (h : LiteralPush hash array items ready placed)
    (prior : ZeroKeyLiteralReady hash array items loop ready)
    (depth : items.length = 3) (size : hash.length = 20) :
    Eval.Payload.Initial.Slots permissions live placed.mem (sp + 1984#64)
      (items ++ [(Core.SequencePool.payload 3, hash)]) array 4 (reader 20) 20 := by
  obtain ⟨contents, owned, slots⟩ := prior.stack.storage
  obtain ⟨itemsLive, arrayLive, free⟩ := owned.withReader slots (prior.space size)
  have data := h.fresh
  have fresh : DataAllocation (spareLive (inserting live (reader 20) 20 items) array 4)
      permissions (Core.SequencePool.payload 3) hash.length := size.symm ▸ data
  have added := itemsLive.appendWithArray (by omega : 0 < hash.length) arrayLive fresh
  refine Eval.Payload.Initial.installedSlots (by simp) (by simp [depth]) ?_
    ⟨contents.append (headersOfReads ?_) (itemsLive.protectedReads ?_) ?_, added⟩ free
  · rw [List.length_append, depth]
    exact h.stack.head
  · rw [depth]
    exact h.stack.prior
  · intro a k span gap
    exact h.kept arrayLive span
      (gap _ _ ((held (by decide)).mono fun _ h => .inl h))
      (gap _ _ ((held (by decide)).mono fun _ h => .inl h))
      (gap _ _ ((held (by decide)).mono fun _ h => .inl h))
  rw [depth]
  exact h.stack.item

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
