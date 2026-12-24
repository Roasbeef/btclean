import BtcLean.Impl.ISA.X86.VerifyUnlockCountWritten

/-!
  # Memory preserved by the entire count invocation

  The caller stores its count at offset 28 and pushes one return link.
  The helper's private frame and SHA scratch are below both. The only
  other writes are inside the existing SHA receiver.

  Checked claims:
  * Every disjoint read survives, including both supplied transaction
    spans and the caller's saved register area.
  * The four-byte local copy still holds the count after the helper RET.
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

open Eval.LegacyHash (allCountFrame)

variable {first second : Memory}

/-- The count path preserves every read outside the nested stack,
the caller's four-byte count and the SHA receiver. -/
theorem CountWritten.kept (h : CountWritten tx i hash signature s start out first second)
    (a : Word) (k : Nat) (stack : DisjointRead (scratchAt compactLink) 4168 a k)
    (slot : DisjointRead (hashSP + 28) 4 a k) (sha : DisjointRead writerContext 104 a k) :
    readLE out.mem a k = readLE s.mem a k := by
  obtain ⟨_, done⟩ := h.run.exit
  have low : DisjointRead (scratchAt compactLink) 4160 a k :=
    by simpa using stack.storeField 0 4160 (by decide)
  have link : DisjointRead writerLink 8 a k := stack.storeField 4160 8 (by decide)
  rw [done.frame _ _ low sha, h.request.mem, allCountFrame]
  exact (link.read_store ..).trans (slot.read_store ..)

/-- All three changes fall within one extended writer range. -/
theorem CountWritten.frame (h : CountWritten tx i hash signature s start out first second) :
    Scan.Framed s.mem out.mem (scratchAt compactLink) 4896 := by
  intro a k gap
  exact h.kept _ _ (by simpa using gap.storeField 0 4168 (by decide))
    (gap.storeField 4196 4 (by decide)) (gap.storeField 4792 104 (by decide))

/-- The four-byte copy of the input count survives the whole helper call. -/
theorem CountWritten.count (h : CountWritten tx i hash signature s start out first second) :
    (readLE out.mem (hashSP + 28) 4).truncate 32 =
      (word tx.body.inputs.val.length).truncate 32 := by
  obtain ⟨_, done⟩ := h.run.exit
  have link : DisjointRead writerLink 8 (hashSP + 28) 4 :=
    separate (by decide) (by decide) (by decide)
  rw [done.frame _ _ (separate (by decide) (by decide) (by decide))
    (separate (by decide) (by decide) (by decide)), h.request.mem, allCountFrame]
  exact (congrArg (BitVec.truncate 32) (link.read_store ..)).trans
    (Btcd.RiscV.readLE_store32 ..)

/-- The full 4096-byte scratch region is disjoint from the two
transaction intervals, including the signature checker. -/
theorem CountWritten.legacy (h : CountWritten tx i hash signature s start out first second) :
    Tokenizer.Keeps Core.Legacy.region s.mem out.mem := by
  intro a inside
  have gap : DisjointRead (scratchAt compactLink) 4896 a 1 := by
    unfold Core.Legacy.region at inside
    apply separate
    · decide
    · omega
    · change 0x26088 + 4896 ≤ a.toNat ∨ a.toNat + 1 ≤ 0x26088
      omega
  have eq := h.frame _ _ gap
  rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte] at eq
  simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
