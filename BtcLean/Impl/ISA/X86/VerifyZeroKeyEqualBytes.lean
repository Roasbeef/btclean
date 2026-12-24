import BtcLean.Impl.ISA.X86.VerifyZeroKeyEqualRequest
import BtcLean.Impl.ISA.X86.VerifyUnlockEqualBytes

/-!
  # Physical comparison bytes after the empty key

  The signature stays in the first slot. The empty key occupies the
  second slot and owns no bytes.

  Checked claims:
  * The CALL push leaves the exact HASH160 of the key and expected bytes readable.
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

open Eval.Payload (SecondCall SecondPath ReadKeeps)

variable {checked next start entry : State}

open Core.StackItems (prior)

variable {invoked : State} {ret : Word}

private theorem compareInput {bytes : List UInt8} {vec : Word}
    (heap : DataAllocation (withItems live items) permissions a bytes.length)
    (data : Core.Output.Holds v.mem vec a (a + 20) bytes)
    (size : bytes.length = 20) (request : CompareCall array fresh v invoked) :
    CompareInput invoked.mem a bytes := by
  rw [size] at heap
  have slot := heap.apart (prior _ (held (a := sp - 8) (n := 8) (by decide)))
  refine ⟨heap.1.2.1, (heap.apart (prior _ (held (by decide)))).flip, ?_⟩
  intro i hi
  have eq := (slot.flip.field i 1 (by omega)).read_store v.mem
    (coreAMD64EvalScriptBase + 18118)
  rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte] at eq
  rw [request.mem]
  refine Eq.trans ?_ (data.2 i hi)
  simpa [word, BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The arguments at the resolved import point to the hash of the empty key
and the distinct literal buffer, respectively. -/
theorem AtZeroKeyEqualVerify.operands
    (h : AtZeroKeyEqualVerify hash signature array fresh call result v)
    (size : hash.length = 20) (request : CompareCall array fresh v invoked) :
    CompareInput invoked.mem (invoked.regs 7) (Hash160.hash160 []) ∧
      CompareInput invoked.mem (invoked.regs 6) hash := by
  obtain ⟨_, _, _, _, _, step⟩ := h.1
  have own := step.stack.storage.2.1.tail.tail
  rw [request.left, request.right]
  exact ⟨compareInput (own.head (by rw [Hash160.hash160_length]; decide)) h.2.2.1
    (Hash160.hash160_length _) request,
    compareInput (own.tail.head (by omega)) h.2.2.2.1 size request⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
