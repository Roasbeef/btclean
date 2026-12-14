import BtcLean.Impl.ISA.X86.VerifyUnlockHashKeeps

/-!
  # The x86-64 interpreter at the returned digest copy

  Copying preserves the parts of the interpreter frame and script
  that are outside the fresh payload, header and pushed link.

  Checked claims:
  * The temporary capacity, mapped delete target, caller and unread
    bytes still refer to the same execution as the stack prefix.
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

variable {returned alloc request stub copied ended : State} {r : Nat → Word}

open BtcLean.Impl.Btcd.RiscV (storeLE)
open Core.StackItems

variable {released after : State} {a : Word} {n : Nat}

/-- The original program and its state remain ready to complete
HASH160 and continue at the 20-byte push opcode. -/
structure Prepared (hash signature key : List UInt8) (ptr address array : Word)
    (call copied : State) : Prop where
  /-- Only the signature and key are occupied so far. -/
  stack : MainStack permissions live copied.mem sp array 4 [(ptr, signature), (address, key)]
  /-- The live source vector retains its actual original capacity. -/
  cap : readLE copied.mem (sp + 976#64) 8 = reader 20 + 20
  /-- The 23 unread bytes still match the selected locking script. -/
  rest : Core.ScriptRange copied.mem (data + 2) (data + 25) (20 :: (hash ++ [136, 172]))
  /-- The frame, cursor, opcode position and two charges survive. -/
  control : ∃ r, copied.regs 12 = r 6 ∧
    Control r (readLE call.mem (sp + 108#64) 4) copied.mem
  /-- The release target remains mapped and executable. -/
  target : Mapped coreAMD64SizedDeleteBase coreAMD64SizedDelete copied.mem ∧
    UserSpan permissions.executable coreAMD64SizedDeleteBase coreAMD64SizedDelete.size

/-- The copy frame protects all fields needed to publish the new
slot and call sized delete again on the separate temporary. -/
theorem Transferred.prepared
    (h : Transferred signature key ptr address array fresh stub copied)
    (base : Removed hash signature key ptr address array fresh call result returned)
    (reserve : Recycled signature key ptr address array fresh returned request alloc)
    (transfer : AtTransfer array fresh alloc stub) (size : hash.length = 20) :
    Prepared hash signature key ptr address array call copied := by
  have kept := h.kept reserve transfer
  have slots := base.release.slots
  obtain ⟨r, script, ctrl⟩ := base.control
  have low : DisjointRead (sp - 8) 8 sp 1848 := separate (by decide) (by decide) (by decide)
  refine ⟨kept.stack slots base.stack, ?_, base.rest.after ?_, ⟨r, ?_,
    ctrl.after (kept.retained slots) h.code⟩, ?_⟩
  · rw [kept.low slots (held (by decide)) (low.field 976 8 (by decide))]
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using base.digest.1.2.2
  · intro i hi
    have bound : i < 23 := by simpa [size] using hi
    have area : DisjointRead (sp - 8) 8 (data + 2) 23 :=
      separate (by decide) (by decide) (by decide)
    have eq := kept.low slots ((held (by decide)).field i 1 bound) (area.field i 1 bound)
    rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte] at eq
    simpa [word, BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq
  · rw [h.abi.2.2.2.1 12 (by decide), transfer.saved.2.1, reserve.saved.2.2.1, script]
  obtain ⟨_, _, image, ex, _, _, mem⟩ := base.release.via
  rw [← mem] at image
  have moved := Eval.preserve reserve.path image ex
  have onReturn : Mapped coreAMD64SizedDeleteBase coreAMD64SizedDelete alloc.mem :=
    reserve.abi.2.2.2.2.mapped (survivorSpan (held (by decide +kernel))) moved
  exact ⟨h.abi.2.2.2.2.mapped (survivorSpan (held (by decide +kernel)))
    (Eval.preserve transfer.path onReturn ex), ex⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
