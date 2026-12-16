import BtcLean.Impl.ISA.X86.VerifyUnlockModeId

/-!
  # The same original outpoint at the second write

  Checked claims:
  * The measured local copy supplies the four-byte output number.
  * Both save locations retain the selected offset over this call.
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

open BtcLean.Serialize

variable {method : UInt8} {body : TxBody}

open Core.Legacy (inputSource)
open BtcLean.Script.Sighash (anyoneCanPay)

/-- Each return from the first writer loads the next four bytes of the
same selected row and submits that number at its own second call. -/
theorem ModeCursor.writeVout
    (h : ModeCursor method body i coin hash signature j bytes s)
    (pc : s.pc = coreAMD64SignatureHashBase + idReturn method)
    (record : s.regs 5 = inputRecord (inputSource i j method.toUInt32))
    (offset : PointOffset method i j s)
    (active : inputSource i j method.toUInt32 < body.inputs.val.length)
    (fits : bytes.length ≤ 2 ^ 22 + 32)
    (scratch : Memory) :
    let number := Codec.encode body.inputs.val[inputSource i j method.toUInt32].prevout.vout
    ∃ out, InputWrite s out j (coreAMD64SignatureHashBase + pointReturn method)
      bytes number scratch ∧
      PointOffset method i j out ∧
      ModeCursor method body i coin hash signature j (bytes ++ number) out := by
  intro number
  obtain ⟨sp, arg, index, script, ctx, _, _⟩ := h.regs
  obtain ⟨_, call, path, site, fs, mem, top, txPtr, r14, bx, r13, obj, _, src, len, off⟩ :=
    modeIndex (f := s.flags) (fs := s.fsBase) h.source.text.1 h.source.text.2 sp record h.temp
      ((inputRange h.source.limits active).1.field 32 4 (by decide)) (readable (by decide))
      (writable (by decide) (by decide)) (writable (by decide) (by decide)) (by decide)
  rw [← pc] at path
  have change (a : Word) (k : Nat) (link : DisjointRead writerLink 8 a k)
      (temp : DisjointRead (hashSP + 152) 4 a k) : readLE call.mem a k = readLE s.mem a k := by
    rw [mem, pointFrame]
    exact (link.read_store ..).trans (temp.read_store ..)
  have frame : InputFrame s.mem call.mem :=
    fun a k lo _ hi => change a k (lo.storeField 4160 8 (by decide))
      (hi.storeField 80 4 (by decide))
  have below : Scan.Framed s.mem call.mem writerLink 632 := by
    intro a k gap
    exact change a k (by simpa using gap.storeField 0 8 (by decide))
      (gap.storeField 160 4 (by decide))
  have port : InputPort s call j (coreAMD64SignatureHashBase + pointReturn method)
      bytes number := by
    refine h.prepare path site fs top ?_ (by unfold pointReturn; split <;> decide) (obj.trans ctx)
      ⟨txPtr.trans arg, r14.trans index, bx.trans script, r13.trans ctx⟩ frame below ?_ ?_ ?_ ?_
    · rw [mem, pointFrame, writerLink, Scan.read_eight]
    all_goals rw [src, len]
    · exact readable (by decide)
    · exact separate (by decide) (by decide) (by decide)
    · exact separate (by decide) (by decide) (by decide)
    have item := (h.source.fields.2.input _ active).1
    have link : DisjointRead (hashSP - 8) 8 (hashSP + 152) 4 :=
      separate (by decide) (by decide) (by decide)
    apply item.vout_copy
    rw [mem, pointFrame, link.read_store, readWriterWord, inputRecord, item.2.1]
    simp [resize]
  have width : number.length = 4 := rfl
  obtain ⟨⟨out, reply⟩, all⟩ := h.respond port (by omega) scratch
  obtain ⟨receipt, live⟩ := all out reply
  refine ⟨out, ⟨call, port, receipt⟩, ?_, live⟩
  unfold PointOffset at offset ⊢
  split at offset
  · rename_i acp
    rw [ite_eq_left acp, receipt.kept.2.2.1, off acp, offset]
  rename_i full
  rw [ite_eq_right full, receipt.frame _ _ (separate (by decide) (by decide) (by decide))
    (separate (by decide) (by decide) (by decide)),
    change _ _ (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide)), offset]

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
