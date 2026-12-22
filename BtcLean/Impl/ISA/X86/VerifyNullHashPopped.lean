import BtcLean.Impl.ISA.X86.VerifyNullHashPop

/-!
  # The remaining stack after deleting the key copy

  The empty vector preceding the key stays occupied. The EVAL frame
  retains the separate digest while the duplicate slot is retired.

  Checked claims:
  * The null signature and original key survive alongside the pending digest.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.Core
open VerifyWitness (sp low)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open Core.SequencePool (reader)
open StackItems (Items)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.TokenizerImages
open StackItems (withItems withRegion Contents Backed restrictFresh)

variable {second : Bool} {b c s t u v : State} {ptr : Word} {n : Nat}
  {flags : Script.Flags} {key sig pk hash : List UInt8} {token : Script.Token}
  {address : Word} {m out heap : Memory} {empty : Bool}

open StackItems

variable {array fresh pos : Word}
  {call result returned request alloc stub copied after ended : State}
  {r : Nat → Word}

variable {a : Word} {i : Nat}

private theorem unchanged
    (h : Dropped [] key 0 keySlot array fresh result returned)
    (low : DisjointRead (sp - 8) 8 a n) (main : DisjointRead (sp + 1992#64) 8 a n)
    (hi : i < n) : returned.mem (a + word i) = result.mem (a + word i) := by
  have eq := h.readAt (low.field i 1 hi) (main.field i 1 hi)
  rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte] at eq
  simpa [word, BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq

/-- The first two slots still hold the null signature and the key.
The end now agrees with two items in the original four slots. -/
theorem droppedNullStack
    (h : Dropped [] key 0 keySlot array fresh result returned)
    (stack : ItemStack permissions live result.mem sp array 4
      [(0, []), (keySlot, key), (fresh, key)]) :
    ItemStack permissions live returned.mem sp array 4 [(0, []), (keySlot, key)] := by
  have low := held (a := sp - 8) (n := 8) (by decide)
  have main := held (a := sp + 1992#64) (n := 8) (by decide)
  obtain ⟨content, owned, slots⟩ := stack.storage
  have final : Contents returned.mem array [(0, []), (keySlot, key), (fresh, key)] :=
    content.after (headersOfReads fun i k fit => h.readAt
      ((stack.apart low).field i k (fit.trans (by simp)))
      ((stack.apart main).field i k (fit.trans (by simp))))
      (owned.protectedReads fun _ _ _ away => h.readAt (away _ _ low) (away _ _ main))
  have sub {items : Items} {x : Word} (hx : withItems live items x) :
      withItems live (items ++ [(fresh, key)]) x := by
    rw [withItems_append]
    exact .inl hx
  refine ⟨by simp, by simp, ?_, ?_, Backed.prefix
    (items := [(0, []), (keySlot, key)]) (rest := [(fresh, key)]) owned,
    restrictFresh slots (fun _ a => sub (items := [(0, []), (keySlot, key)]) a)⟩
  · obtain ⟨_, edge, _, _, _, _, mem⟩ := h.via
    rw [mem, edge.mem]
    have gap : DisjointRead (sp - 8) 8 (sp + 1984#64) 24 :=
      separate (by decide) (by decide) (by decide)
    exact (stack.header.setFinish (array + 48#64)).after fun i hi =>
      (gap.field i 8 hi).read_store ..
  intro i hi
  have bound : i < 2 := hi
  interval_cases i
  · exact final 0 (by simp)
  exact final 1 (by simp)

/-- The pop and release preserve the entire separate hash vector and
the 23 unread script bytes beginning with the push length. -/
theorem droppedNullRemaining
    (h : Dropped [] key 0 keySlot array fresh result returned)
    (endAt : NullHashed hash key array fresh call result)
    (size : hash.length = 20) :
    Core.Output.Holds returned.mem (sp + 960#64) (reader 20) (reader 20 + 20)
      (Hash160.hash160 key) ∧
    Core.ScriptRange returned.mem (data + 2) (data + 25) (20 :: (hash ++ [136, 172])) := by
  refine ⟨⟨endAt.digest.1.after ?_, ?_⟩, endAt.rest.after ?_⟩
  · intro i hi
    exact h.readAt ((show DisjointRead (sp - 8) 8 (sp + 960#64) 24 from
      separate (by decide) (by decide) (by decide)).field i 8 hi)
      ((show DisjointRead (sp + 1992#64) 8 (sp + 960#64) 24 from
        separate (by decide) (by decide) (by decide)).field i 8 hi)
  · intro i hi
    have small := hi.trans_le (Hash160.hash160_length key).le
    rw [unchanged h (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide)) small]
    exact endAt.digest.2 i hi
  intro i hi
  have bound : i < 23 := by simpa [size] using hi
  exact unchanged h (separate (by decide) (by decide) (by decide))
    (separate (by decide) (by decide) (by decide)) bound

/-- After the duplicated key is released, the remaining two slots and
pending digest retain their exact vectors. -/
structure NullRemoved (hash key : List UInt8) (array fresh : Word)
    (call result returned : State) : Prop where
  /-- The popped entry is the original third allocation. -/
  release : Dropped [] key 0 keySlot array fresh result returned
  /-- Only the signature and the original key remain on the stack. -/
  stack : ItemStack permissions live returned.mem sp array 4 [(0, []), (keySlot, key)]
  /-- The temporary vector still stores the complete specification digest. -/
  digest : Core.Output.Holds returned.mem (sp + 960#64) (reader 20) (reader 20 + 20)
    (Hash160.hash160 key)
  /-- The locking script retains the hash push and the two following opcodes. -/
  rest : Core.ScriptRange returned.mem (data + 2) (data + 25) (20 :: (hash ++ [136, 172]))
  /-- Both charges, the script cursor, call frame and opcode position survive. -/
  control : ∃ r, returned.regs 12 = r 6 ∧
    Control r (readLE call.mem (sp + 108#64) 4) returned.mem

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
