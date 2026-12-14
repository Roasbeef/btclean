import BtcLean.Impl.ISA.X86.VerifyUnlockHashDrop

/-!
  # The x86-64 stack after retiring the duplicate

  The sized-delete response returns to the interpreter. Its only
  changes since the local hash result are the stack end and link.

  Checked claims:
  * The caller keeps both original items, the entire four-slot array,
    the 20-byte result and the unread locking script.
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
open Core.SequencePool (reader)
open Scan (Framed)

variable {array fresh : Word} {last ctor back call out done : State} {heap scratch : Memory}

variable {ripemd fin wrote result : State}

open BtcLean.Impl.ISA.TokenizerImages
open Core.SequencePool (payload)
open Core.StackItems (withRegion)

variable {u t entry pop : State} {r : Nat → Word}

open Core.StackItems
variable {returned : State} {a : Word} {n i : Nat}

/-- Reads outside the occupied end and saved link are unchanged. -/
theorem Dropped.readAt
    (h : Dropped signature key ptr address array fresh result returned)
    (low : DisjointRead (sp - 8) 8 a n) (main : DisjointRead (sp + 1992#64) 8 a n) :
    readLE returned.mem a n = readLE result.mem a n := by
  obtain ⟨_, edge, _, _, _, _, mem⟩ := h.via
  rw [mem, edge.mem, low.read_store]
  exact main.read_store ..

private theorem unchanged
    (h : Dropped signature key ptr address array fresh result returned)
    (low : DisjointRead (sp - 8) 8 a n) (main : DisjointRead (sp + 1992#64) 8 a n)
    (hi : i < n) : returned.mem (a + word i) = result.mem (a + word i) := by
  have eq := h.readAt (low.field i 1 hi) (main.field i 1 hi)
  rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte] at eq
  simpa [word, BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq

/-- Both original payloads are still owned and held by the first two
slots. The end now agrees with two items in the original four slots. -/
theorem Dropped.stack
    (h : Dropped signature key ptr address array fresh result returned)
    (stack : MainStack permissions live result.mem sp array 4
      [(ptr, signature), (address, key), (fresh, key)]) :
    MainStack permissions live returned.mem sp array 4 [(ptr, signature), (address, key)] := by
  have low := held (a := sp - 8) (n := 8) (by decide)
  have main := held (a := sp + 1992#64) (n := 8) (by decide)
  obtain ⟨content, owned, slots⟩ := stack.storage
  have final : Contents returned.mem array [(ptr, signature), (address, key), (fresh, key)] :=
    content.after (headersOfReads fun i k fit => h.readAt
      ((stack.apart low).field i k (fit.trans (by simp)))
      ((stack.apart main).field i k (fit.trans (by simp))))
      (owned.protectedReads fun _ _ _ away => h.readAt (away _ _ low) (away _ _ main))
  have sub {items : Items} {x : Word} (hx : withItems live items x) :
      withItems live (items ++ [(fresh, key)]) x := by
    rw [withItems_append]
    exact .inl hx
  refine ⟨by simp, by simp, ?_, ?_, ⟨owned.head.1,
    restrictFresh owned.head.2 (fun _ a => sub (items := [(address, key)]) a),
    owned.tail.head.1, restrictFresh owned.tail.head.2 (fun _ a => sub (items := []) a),
    trivial⟩,
    restrictFresh slots (fun _ a => sub (items := [(ptr, signature), (address, key)]) a)⟩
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
theorem Dropped.remaining
    (h : Dropped signature key ptr address array fresh result returned)
    (endAt : Hashed hash signature key array ptr address fresh call result)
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

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
