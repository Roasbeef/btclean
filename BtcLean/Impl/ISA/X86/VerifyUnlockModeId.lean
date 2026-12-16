import BtcLean.Impl.ISA.X86.VerifyUnlockModePort
import BtcLean.Impl.ISA.X86.VerifyUnlockModeVector

/-!
  # The effective x86-64 outpoint hash

  Checked claims:
  * The first write transmits exactly the original row's 32 hash bytes.
  * The caller retains that same row's offset under every scratch choice.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate Segment)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Eval.LegacyHash
open Core.Legacy (checker transaction BodyAt)
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address array : Word} {m heap : Memory}
  {v u t d ctor back call out : State} {tx : Tx} {input : TxIn} {i : Nat} {coin : Coin}
  {j n : Nat} {bytes data : List UInt8} {start s y next : State} {scratch first second : Memory}

variable {method : UInt8} {body : TxBody}

open Core.Legacy (inputSource)
open BtcLean.Script.Sighash (anyoneCanPay)

/-- The original row at the effective position supplies the outpoint hash and
its byte offset survives the linked write. -/
theorem ModeCursor.writeTxid
    (h : ModeCursor method body i coin hash signature j bytes s)
    (pc : s.pc = coreAMD64SignatureHashBase + idSite method) (vector : s.regs 0 = 0x2500000)
    (saved : anyoneCanPay method.toUInt32 → readLE s.mem (hashSP + 72) 8 = word (104 * i))
    (active : inputSource i j method.toUInt32 < body.inputs.val.length)
    (fits : bytes.length ≤ 2 ^ 22) (scratch : Memory) :
    let id := body.inputs.val[inputSource i j method.toUInt32].prevout.txid.bytes
    ∃ out, InputWrite s out j (coreAMD64SignatureHashBase + idReturn method) bytes id scratch ∧
      out.regs 5 = inputRecord (inputSource i j method.toUInt32) ∧ PointOffset method i j out ∧
      ModeCursor method body i coin hash signature j (bytes ++ id) out := by
  intro id
  obtain ⟨sp, arg, index, script, ctx, _, _⟩ := h.regs
  obtain ⟨_, call, path, site, fs, mem, top, txPtr, r14, bx, r13, obj, bp, src, len, off⟩ :=
    modeId (f := s.flags) (fs := s.fsBase) h.source.text.1 h.source.text.2 sp vector index
      saved (readable (by decide))
      (writable (by decide) (by decide)) (writable (by decide) (by decide)) (by decide)
  rw [← pc] at path
  have change : Scan.Framed s.mem call.mem writerLink 32 := by
    intro a k gap
    have link : DisjointRead writerLink 8 a k := by simpa using gap.storeField 0 8 (by decide)
    have slot : DisjointRead (hashSP + 16) 8 a k := gap.storeField 24 8 (by decide)
    rw [mem, ← writerLink, link.read_store, idSlot]
    split
    · rfl
    exact slot.read_store ..
  have frame : InputFrame s.mem call.mem :=
    fun a k lo _ _ => change a k (lo.storeField 4160 32 (by decide))
  have below : Scan.Framed s.mem call.mem writerLink 632 := by
    intro a k gap
    exact change a k (by simpa using gap.storeField 0 32 (by decide))
  have port : InputPort s call j (coreAMD64SignatureHashBase + idReturn method)
      bytes id := by
    refine h.prepare path site fs top ?_ (by unfold idReturn; split <;> decide) (obj.trans ctx)
      ⟨txPtr.trans arg, r14, bx.trans script, r13.trans ctx⟩ frame below ?_ ?_ ?_ ?_
    · rw [mem, writerLink, Scan.read_eight]
    all_goals rw [src, len]
    · have header := (inputRange h.source.limits active).1
      have field : UserSpan permissions.readable
          (inputRecord (inputSource i j method.toUInt32)) 32 :=
        by simpa using header.field 0 32 (by decide)
      exact field
    · have bounds := (inputRange h.source.limits active).2
      change DisjointRead writerContext 104 (inputRecord (inputSource i j method.toUInt32)) 32
      exact separate (by decide) (by omega) (.inl (le_trans (by decide) bounds.1))
    · have bounds := (inputRange h.source.limits active).2
      change DisjointRead (scratchAt writerLink) 4104
        (inputRecord (inputSource i j method.toUInt32)) 32
      exact separate (by decide) (by omega) (.inl (le_trans (by decide) bounds.1))
    exact (((h.source.after frame.span).fields.2.input _ active).1).txid
  have n : id.length = 32 := body.inputs.val[inputSource i j method.toUInt32].prevout.txid.property
  obtain ⟨⟨out, reply⟩, all⟩ := h.respond port (by omega) scratch
  obtain ⟨receipt, live⟩ := all out reply
  refine ⟨out, ⟨call, port, receipt⟩, receipt.kept.2.1.trans bp, ?_, live⟩
  have link : DisjointRead writerLink 8 (hashSP + 16) 8 :=
    separate (by decide) (by decide) (by decide)
  unfold PointOffset
  split
  · exact receipt.kept.2.2.1.trans (off (by assumption))
  rw [receipt.frame _ _ (separate (by decide) (by decide) (by decide))
    (separate (by decide) (by decide) (by decide)), mem, ← writerLink,
    link.read_store, idSlot, ite_eq_right (by assumption), inputSource,
    ite_eq_right (by assumption), Scan.read_eight]

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
