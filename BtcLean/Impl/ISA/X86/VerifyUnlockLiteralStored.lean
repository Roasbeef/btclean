import BtcLean.Impl.ISA.X86.VerifyUnlockLiteralPush

/-!
  # Four owned x86-64 P2PKH stack entries

  The fourth payload is separate from all three earlier payloads
  and the current reader. Restoring the two spill words to the live
  set is safe because the allocation lies outside those words.

  Checked claims:
  * All earlier headers and payload bytes survive publication.
  * The same capacity-four allocation is now full and remains
    separate from the entire reader allocation.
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

/-- Reads of live payloads outside the spill, link and two stack
updates remain valid at the depth check. -/
theorem LiteralPush.kept
    (h : LiteralPush hash array items ready placed)
    (slots : DataAllocation (inserting live (reader 20) 20 items) permissions array 96)
    (span : Span (inserting live (reader 20) 20 items) a n)
    (low : DisjointRead (sp - 24) 24 a n)
    (spill : DisjointRead (sp + 112#64) 8 a n)
    (main : DisjointRead (sp + 1984#64) 24 a n) :
    readLE placed.mem a n = readLE ready.mem a n := by
  have held := keepSpan (sp := sp) span (by simpa using low.storeField 0 16 (by decide))
  exact h.stack.effects _ _ (held.mono fun _ h => .inl h) (low.storeField 16 8 (by decide))
    spill (main.storeField 8 8 (by decide)) ((slots.apart span).storeField 72 24 (by decide))

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- Four items now occupy the same header array. All four payloads
remain separate from the reader and the interpreter frame. -/
theorem LiteralPush.stored
    (h : LiteralPush hash array items ready placed)
    (prior : LiteralReady hash array items loop ready)
    (depth : items.length = 3) (size : hash.length = 20) :
    Stack permissions live placed.mem array 4 (items ++ [(payload 3, hash)]) (reader 20) 20 := by
  obtain ⟨contents, owned, slots⟩ := prior.stack.storage
  obtain ⟨itemsLive, arrayLive, free⟩ := owned.withReader slots (prior.space size)
  have data := h.fresh
  have fresh : DataAllocation (spareLive (inserting live (reader 20) 20 items) array 4)
      permissions (payload 3) hash.length := size.symm ▸ data
  have added := itemsLive.appendWithArray (by omega : 0 < hash.length) arrayLive fresh
  refine Stack.inserted ⟨contents.append (headersOfReads ?_) (itemsLive.protectedReads ?_) ?_,
    added⟩ free (by simp) (by simp [depth])
  · rw [depth]
    exact h.stack.prior
  · intro a k span gap
    exact h.kept arrayLive span
      (gap _ _ ((held (by decide)).mono fun _ h => .inl h))
      (gap _ _ ((held (by decide)).mono fun _ h => .inl h))
      (gap _ _ ((held (by decide)).mono fun _ h => .inl h))
  rw [depth]
  exact h.stack.item

/-- The visible stack header reaches its original limit after the
push. The reader still owns the full capacity of its own allocation. -/
theorem LiteralPush.main
    (h : LiteralPush hash array items ready placed)
    (prior : LiteralReady hash array items loop ready)
    (depth : items.length = 3) (size : hash.length = 20) :
    let next := items ++ [(payload 3, hash)]
    MainStack permissions live placed.mem sp array 4 next ∧
    DataAllocation (occupied live array 4 next) permissions (reader 20) 20 := by
  have after := h.stored prior depth size
  refine ⟨⟨List.length_pos_iff.mp after.depth, after.fits, ?_, after.stored⟩, after.reader⟩
  rw [stackEnd, List.length_append, depth]
  exact h.stack.head

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
