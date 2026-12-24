import BtcLean.Impl.ISA.X86.VerifyZeroKeyHashPop

/-!
  # The stack after removing the empty HASH160 input

  The first two slots retain their headers and payload. The pending
  digest and unread locking bytes are outside the changed end.

  Checked claims:
  * The signature and original empty key are the only active items.
  * The separate vector still holds HASH160 of the empty byte string.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.Core
open VerifyWitness (sp low)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages
open Core.SequencePool (reader)
open StackItems (Items withItems withRegion Contents Backed restrictFresh headersOfReads)
open Eval.Payload.Initial (zeroKeyItems)

set_option maxRecDepth 65536

variable {flags : Script.Flags} {signature hash : List UInt8} {a array fresh : Word} {i n : Nat}
  {s call result returned : State}

private theorem unchanged (h : ZeroKeyDropped signature array fresh result returned)
    (main : DisjointRead (sp + 1992#64) 8 a n)
    (hi : i < n) : returned.mem (a + word i) = result.mem (a + word i) := by
  have eq := h.readAt (main.field i 1 hi)
  rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte] at eq
  simpa [word, BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq

/-- The end agrees with two items in the original four slots. -/
theorem ZeroKeyDropped.stack (h : ZeroKeyDropped signature array fresh result returned)
    (stack : ItemStack permissions live result.mem sp array 4
      (zeroKeyItems signature ++ [(0, [])])) :
    ItemStack permissions live returned.mem sp array 4
      (zeroKeyItems signature) := by
  have main := held (a := sp + 1992#64) (n := 8) (by decide)
  obtain ⟨content, owned, slots⟩ := stack.storage
  have final : Contents returned.mem array
      (zeroKeyItems signature ++ [(0, [])]) :=
    content.after (headersOfReads fun i k fit => h.readAt
      ((stack.apart main).field i k (fit.trans (show 72 ≤ 96 by decide))))
      (owned.protectedReads fun _ _ _ away => h.readAt (away _ _ main))
  refine ⟨List.cons_ne_nil _ _, show 2 ≤ 4 by decide, ?_, ?_,
    Backed.prefix (rest := [(0, [])]) owned, restrictFresh slots fun _ held => ?_⟩
  · rw [h.mem]
    exact stack.header.setFinish (array + 48#64)
  · intro i hi
    have bound : i < 2 := hi
    interval_cases i
    · exact final 0 (show 0 < 3 by decide)
    exact final 1 (show 1 < 3 by decide)
  rw [StackItems.withItems_append]
  exact .inl held

/-- The two original items, digest and script remain after the null pop. -/
structure ZeroKeyRemoved (hash signature : List UInt8) (array fresh : Word)
    (call result returned : State) : Prop where
  /-- The third slot was removed without a library call. -/
  release : ZeroKeyDropped signature array fresh result returned
  /-- Only the signature and the original empty key remain on the stack. -/
  stack : ItemStack permissions live returned.mem sp array 4
    (zeroKeyItems signature)
  /-- The temporary vector still stores the complete specification digest. -/
  digest : Core.Output.Holds returned.mem (sp + 960#64) (reader 20) (reader 20 + 20)
    (Hash160.hash160 [])
  /-- The locking script retains the hash push and the two following opcodes. -/
  rest : Core.ScriptRange returned.mem (data + 2) (data + 25) (20 :: (hash ++ [136, 172]))
  /-- Both charges, the script cursor, call frame and opcode position survive. -/
  control : ∃ r, returned.regs 12 = r 6 ∧
    Control r (readLE call.mem (sp + 108#64) 4) returned.mem

/-- Every finalized empty-key digest reaches the two-item continuation. -/
theorem ZeroKeyDigested.removed (h : ZeroKeyDigested flags hash signature s call result)
    (size : hash.length = 20) :
    ∃ returned, ZeroKeyRemoved hash signature (Core.SequencePool.headers 4)
      (Core.SequencePool.payload 2) call result returned := by
  obtain ⟨returned, del⟩ := h.drop
  refine ⟨returned, del, del.stack h.value.stack, ⟨h.value.digest.1.after ?_, ?_⟩,
    h.value.rest.after ?_, s.regs, del.saved.2.2.1.trans h.script,
    h.control.after del.retained del.image⟩
  · intro i hi
    exact del.readAt ((show DisjointRead (sp + 1992#64) 8 (sp + 960#64) 24 from
      separate (by decide) (by decide) (by decide)).field i 8 hi)
  · intro i hi
    have small := hi.trans_le (Hash160.hash160_length []).le
    rw [unchanged del (separate (by decide) (by decide) (by decide)) small]
    exact h.value.digest.2 i hi
  intro i hi
  have bound : i < 23 := by simpa [size] using hi
  exact unchanged del (separate (by decide) (by decide) (by decide)) bound

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
