import BtcLean.Impl.ISA.X86.VerifyUnlockInputWrite

/-!
  # The output number of the current ordinary input

  The writer reloads its scalar temporary pointer and copies the
  output number from the record held across the preceding SHA call.
  The local count and selected index are both outside these stores.

  Checked claims:
  * The second outpoint write contains exactly the selected record's
    four output-index bytes in wire order.
  * The writer resumes at the input selection comparison with the
    current record offset intact.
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

variable {body : TxBody}

/-- The output number is read from the same record whose transaction ID
has just been hashed. Its four-byte copy is submitted to the writer. -/
theorem InputCursor.writeVout (h : InputCursor body i coin hash signature j bytes s)
    (pc : s.pc = coreAMD64SignatureHashBase + 681) (record : s.regs 5 = inputRecord j)
    (offset : readLE s.mem (hashSP + 16) 8 = word (104 * j))
    (active : j < body.inputs.val.length) (fits : bytes.length ≤ 2 ^ 22 + 32)
    (scratch : Memory) :
    let number := Codec.encode body.inputs.val[j].prevout.vout
    ∃ out, InputWrite s out j (coreAMD64SignatureHashBase + 709) bytes number scratch ∧
      readLE out.mem (hashSP + 16) 8 = word (104 * j) ∧
      InputCursor body i coin hash signature j (bytes ++ number) out := by
  intro number
  obtain ⟨sp, arg, index, script, ctx, _, _⟩ := h.regs
  obtain ⟨_, call, path, site, fs, mem, top, txPtr, r14, bx, r13, obj, _, src, len⟩ :=
    voutCall (f := s.flags) (fs := s.fsBase) h.source.text.1 h.source.text.2 sp record h.temp
      ((inputRange h.source.limits active).1.field 32 4 (by decide)) (readable (by decide))
      (writable (by decide) (by decide)) (writable (by decide) (by decide)) (by decide)
  rw [← pc] at path
  have change (a : Word) (k : Nat) (link : DisjointRead writerLink 8 a k)
      (temp : DisjointRead (hashSP + 152) 4 a k) : readLE call.mem a k = readLE s.mem a k := by
    rw [mem, voutFrame]
    exact (link.read_store ..).trans (temp.read_store ..)
  have frame : InputFrame s.mem call.mem :=
    fun a k lo _ hi => change a k (lo.storeField 4160 8 (by decide))
      (hi.storeField 80 4 (by decide))
  have below : Scan.Framed s.mem call.mem writerLink 632 := by
    intro a k gap
    exact change a k (by simpa using gap.storeField 0 8 (by decide))
      (gap.storeField 160 4 (by decide))
  have port : InputPort s call j (coreAMD64SignatureHashBase + 709) bytes number := by
    refine h.prepare path site fs top ?_ (by decide) (obj.trans ctx)
      ⟨txPtr.trans arg, r14.trans index, bx.trans script, r13.trans ctx⟩ frame below ?_ ?_ ?_ ?_
    · rw [mem, voutFrame, writerLink, Scan.read_eight]
    all_goals rw [src, len]
    · exact readable (by decide)
    · exact separate (by decide) (by decide) (by decide)
    · exact separate (by decide) (by decide) (by decide)
    have item := (h.source.fields.2.input j active).1
    have link : DisjointRead (hashSP - 8) 8 (hashSP + 152) 4 :=
      separate (by decide) (by decide) (by decide)
    apply item.vout_copy
    rw [mem, voutFrame, link.read_store, readWriterWord, inputRecord, item.2.1]
    simp [resize]
  have width : number.length = 4 := rfl
  obtain ⟨⟨out, reply⟩, all⟩ := h.respond port (by omega) scratch
  obtain ⟨receipt, live⟩ := all out reply
  refine ⟨out, ⟨call, port, receipt⟩, ?_, live⟩
  rw [receipt.frame _ _ (separate (by decide) (by decide) (by decide))
    (separate (by decide) (by decide) (by decide)),
    change _ _ (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide)), offset]

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
