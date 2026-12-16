import BtcLean.Impl.ISA.X86.VerifyUnlockInputWrite

/-!
  # The current input's transaction ID

  The counter in R14 selects a 104-byte input. The caller saves the
  current offset below the immutable index, passes the leading 32
  bytes to SHA and retains the current record in RBP.

  Checked claims:
  * The actual 32-byte slice is the original outpoint hash.
  * The response returns to offset 681 with the hash appended and
    the record pointer and offset still available.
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

variable {body : TxBody}

/-- The first outpoint write preserves the record address, saved offset
and caller state while extending the hash by the current transaction ID. -/
theorem InputCursor.writeTxid (h : InputCursor body i coin hash signature j bytes s)
    (pc : s.pc = coreAMD64SignatureHashBase + 640) (vector : s.regs 0 = 0x2500000)
    (active : j < body.inputs.val.length) (fits : bytes.length ≤ 2 ^ 22) (scratch : Memory) :
    let id := body.inputs.val[j].prevout.txid.bytes
    ∃ out, InputWrite s out j (coreAMD64SignatureHashBase + 681) bytes id scratch ∧
      out.regs 5 = inputRecord j ∧ readLE out.mem (hashSP + 16) 8 = word (104 * j) ∧
      InputCursor body i coin hash signature j (bytes ++ id) out := by
  intro id
  obtain ⟨sp, arg, index, script, ctx, _, _⟩ := h.regs
  obtain ⟨_, call, path, site, fs, mem, top, txPtr, r14, bx, r13, obj, bp, src, len⟩ :=
    txidCall (f := s.flags) (fs := s.fsBase) h.source.text.1 h.source.text.2 sp vector index
      (writable (by decide) (by decide)) (writable (by decide) (by decide)) (by decide)
  rw [← pc] at path
  have change : Scan.Framed s.mem call.mem writerLink 32 := by
    intro a k gap
    have link : DisjointRead writerLink 8 a k := by simpa using gap.storeField 0 8 (by decide)
    have slot : DisjointRead (hashSP + 16) 8 a k := gap.storeField 24 8 (by decide)
    rw [mem, txidFrame]
    exact (link.read_store ..).trans (slot.read_store ..)
  have frame : InputFrame s.mem call.mem :=
    fun a k lo _ _ => change a k (lo.storeField 4160 32 (by decide))
  have below : Scan.Framed s.mem call.mem writerLink 632 := by
    intro a k gap
    exact change a k (by simpa using gap.storeField 0 32 (by decide))
  have port : InputPort s call j (coreAMD64SignatureHashBase + 681) bytes id := by
    refine h.prepare path site fs top ?_ (by decide) (obj.trans ctx)
      ⟨txPtr.trans arg, r14, bx.trans script, r13.trans ctx⟩ frame below ?_ ?_ ?_ ?_
    · rw [mem, txidFrame, writerLink, Scan.read_eight]
    all_goals rw [src, len]
    · have header := (inputRange h.source.limits active).1
      have field : UserSpan permissions.readable (inputRecord j) 32 :=
        by simpa using header.field 0 32 (by decide)
      exact field
    · have bounds := (inputRange h.source.limits active).2
      change DisjointRead writerContext 104 (inputRecord j) 32
      exact separate (by decide) (by omega) (.inl (le_trans (by decide) bounds.1))
    · have bounds := (inputRange h.source.limits active).2
      change DisjointRead (scratchAt writerLink) 4104 (inputRecord j) 32
      exact separate (by decide) (by omega) (.inl (le_trans (by decide) bounds.1))
    exact (((h.source.after frame.span).fields.2.input j active).1).txid
  have n : id.length = 32 := body.inputs.val[j].prevout.txid.property
  obtain ⟨⟨out, reply⟩, all⟩ := h.respond port (by omega) scratch
  obtain ⟨receipt, live⟩ := all out reply
  refine ⟨out, ⟨call, port, receipt⟩, receipt.kept.2.1.trans bp, ?_, live⟩
  have link : DisjointRead writerLink 8 (hashSP + 16) 8 :=
    separate (by decide) (by decide) (by decide)
  rw [receipt.frame _ _ (separate (by decide) (by decide) (by decide))
    (separate (by decide) (by decide) (by decide)), mem, txidFrame]
  exact (link.read_store ..).trans (Scan.read_eight ..)

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
