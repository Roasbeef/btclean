import BtcLean.Impl.ISA.X86.VerifyUnlockModeCountWritten

/-!
  # Memory preserved by the entire count invocation

  The full vector arm stores its count at offset 28. Both push a link.
  The helper's private frame and SHA scratch are below both. The only
  other writes are inside the existing SHA receiver.

  Checked claims:
  * Every disjoint read survives, including both supplied transaction
    spans and the caller's saved register area.
  * On the full vector path the count survives the helper RET.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate Segment)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Eval.Compact
open Core.Legacy (checker transaction BodyAt)
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address array : Word} {m heap : Memory}
  {v u t d ctor back call out : State} {tx : Tx} {input : TxIn} {i : Nat} {coin : Coin}
  {n : Nat} {bytes data : List UInt8} {start s w next : State} {scratch : Memory}

open Eval.LegacyHash (countLocal countBP countResume)

variable {first second : Memory} {method : UInt8}

/-- The count path preserves every read outside the nested stack,
the caller's four-byte count and the SHA receiver. -/
theorem ModeCountWritten.kept (h : ModeCountWritten method tx i hash signature
      s start out first second)
    (a : Word) (k : Nat) (stack : DisjointRead (scratchAt compactLink) 4168 a k)
    (slot : DisjointRead (hashSP + 28) 4 a k) (sha : DisjointRead writerContext 104 a k) :
    readLE out.mem a k = readLE s.mem a k := by
  obtain ⟨_, done⟩ := h.run.exit
  have low : DisjointRead (scratchAt compactLink) 4160 a k :=
    by simpa using stack.storeField 0 4160 (by decide)
  have link : DisjointRead writerLink 8 a k := stack.storeField 4160 8 (by decide)
  rw [done.frame _ _ low sha, h.request.mem, link.read_store, countLocal]
  split
  · rfl
  exact slot.read_store ..

/-- All three changes fall within one extended writer range. -/
theorem ModeCountWritten.frame (h : ModeCountWritten method tx i hash signature
      s start out first second) :
    Scan.Framed s.mem out.mem (scratchAt compactLink) 4896 := by
  intro a k gap
  exact h.kept _ _ (by simpa using gap.storeField 0 4168 (by decide))
    (gap.storeField 4196 4 (by decide)) (gap.storeField 4792 104 (by decide))

/-- The full vector path keeps its input count throughout the helper call. -/
theorem ModeCountWritten.fullCount (h : ModeCountWritten method tx i hash signature
      s start out first second)
    (full : ¬Script.Sighash.anyoneCanPay method.toUInt32) :
    (readLE out.mem (hashSP + 28) 4).truncate 32 =
      (word tx.body.inputs.val.length).truncate 32 := by
  obtain ⟨_, done⟩ := h.run.exit
  have link : DisjointRead writerLink 8 (hashSP + 28) 4 :=
    separate (by decide) (by decide) (by decide)
  rw [done.frame _ _ (separate (by decide) (by decide) (by decide))
    (separate (by decide) (by decide) (by decide)), h.request.mem, countLocal, ite_eq_right full,
    Core.Legacy.inputCount, ite_eq_right full]
  exact (congrArg (BitVec.truncate 32) (link.read_store ..)).trans
    (Btcd.RiscV.readLE_store32 ..)

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
