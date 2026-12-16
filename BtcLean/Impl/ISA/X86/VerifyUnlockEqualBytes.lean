import BtcLean.Impl.ISA.X86.VerifyUnlockEqualRequest
import BtcLean.Impl.ISA.Core.Memcmp

/-!
  # The two actual x86-64 comparison buffers

  The stack owns the computed digest and the literal commitment.
  Neither region overlaps the pushed link or library scratch.

  Checked claims:
  * Both actual argument registers point at readable twenty-byte inputs.
  * Every permitted EAX result is zero exactly on equality of
    the original digest and the original locking commitment.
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

open Eval.Payload (SecondCall SecondPath ReadKeeps)

variable {checked next start entry : State}


open Core.StackItems (prior)

variable {invoked : State} {ret : Word}


/-- One caller operand is readable, separated from the full callee
area, and contains exactly the given bytes. -/
def CompareInput (m : Memory) (a : Word) (bytes : List UInt8) : Prop :=
  UserSpan permissions.readable a 20 ∧ DisjointRead (scratchAt (sp - 8)) 4104 a 20 ∧
    ∀ i (hi : i < bytes.length), m (a + word i) = bytes[i].toBitVec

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

/-- The arguments at the resolved import point to the hash of
the original key and the distinct literal buffer, respectively. -/
theorem AtEqualVerify.operands
    (h : AtEqualVerify hash signature key ptr address array fresh call result v)
    (size : hash.length = 20) (request : CompareCall array fresh v invoked) :
    CompareInput invoked.mem (invoked.regs 7) (Hash160.hash160 key) ∧
      CompareInput invoked.mem (invoked.regs 6) hash := by
  obtain ⟨_, _, _, _, _, step⟩ := h.1
  have own := step.stack.storage.2.1.2.2.2.2
  rw [request.left, request.right]
  exact ⟨compareInput own.2.1 h.2.2.1 (Hash160.hash160_length _) request,
    compareInput own.2.2.2.1 h.2.2.2.1 size request⟩

/-- The service compares RDX bytes of the reached RDI and RSI inputs. -/
def CompareReply (invoked : State) (ret : Word) : Prop :=
  Core.Memcmp.Response invoked.mem (invoked.regs 7) (invoked.regs 6) (invoked.regs 2).toNat ret

omit supplied in
/-- Every permitted reply to this reached call has low 32 bits zero
precisely when the key hash agrees with the locking script. -/
theorem CompareReply.zero (h : CompareReply invoked ret) (size : hash.length = 20)
    (request : CompareCall array fresh v invoked)
    (left : CompareInput invoked.mem (invoked.regs 7) (Hash160.hash160 key))
    (right : CompareInput invoked.mem (invoked.regs 6) hash) :
    ret.truncate 32 = 0 ↔ Hash160.hash160 key = hash := by
  unfold CompareReply at h
  rw [request.len] at h
  exact h.zero (Hash160.hash160_length _) size left.2.2 right.2.2

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
