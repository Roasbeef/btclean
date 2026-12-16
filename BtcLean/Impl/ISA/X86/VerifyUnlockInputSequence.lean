import BtcLean.Impl.ISA.X86.EvalLegacyInputSequence
import BtcLean.Impl.ISA.X86.VerifyUnlockInputPoint

/-!
  # The checked sequence call on a method-one input

  The loop reloads the record offset saved before the outpoint
  writes. It never takes a sequence value from the signing index.

  Checked claims:
  * The next four bytes match the same input's sequence. The
    caller reaches the unsigned count test with index increased by one.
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

variable {body : TxBody} {mid : State}

/-- The active input's saved offset selects its sequence. The caller
writes the original four bytes and advances the index for the test. -/
theorem InputCursor.writeSequence (h : InputCursor body i coin hash signature j bytes s)
    (pc : s.pc = coreAMD64SignatureHashBase + 903)
    (offset : readLE s.mem (hashSP + 16) 8 = word (104 * j))
    (active : j < body.inputs.val.length) (fits : bytes.length + 4 < 2 ^ 64)
    (scratch : Memory) :
    let seq := Codec.encode body.inputs.val[j].sequence
    ∃ out, InputWrite s out (j + 1) (coreAMD64SignatureHashBase + 947) bytes seq scratch ∧
      InputCursor body i coin hash signature (j + 1) (bytes ++ seq) out := by
  intro seq
  obtain ⟨sp, arg, index, script, ctx, _, _⟩ := h.regs
  obtain ⟨_, call, path, site, fs, mem, top, txPtr, r14, bx, r13, obj, src, len⟩ :=
    sequenceCall (f := s.flags) (fs := s.fsBase) h.source.text.1 h.source.text.2 sp arg
      h.source.fields.2.inputStart offset (readable (by decide)) (readable (by decide))
      ((inputRange h.source.limits active).1.field 72 4 (by decide))
      (writable (by decide) (by decide)) (writable (by decide) (by decide)) (by decide)
  change call.mem = sequenceFrame s.mem hashSP coreAMD64SignatureHashBase (inputRecord j) at mem
  have nextIndex : call.regs 14 = word (j + 1) := by
    rw [r14, index, word, word, BitVec.ofNat_add]
    rfl
  rw [← pc] at path
  have change (a : Word) (k : Nat) (link : DisjointRead writerLink 8 a k)
      (temp : DisjointRead (hashSP + 144) 4 a k) : readLE call.mem a k = readLE s.mem a k := by
    rw [mem, sequenceFrame]
    exact (link.read_store ..).trans (temp.read_store ..)
  have frame : InputFrame s.mem call.mem :=
    fun a k lo _ hi => change a k (lo.storeField 4160 8 (by decide))
      (hi.storeField 72 4 (by decide))
  have below : Scan.Framed s.mem call.mem writerLink 632 := by
    intro a k gap
    exact change a k (by simpa using gap.storeField 0 8 (by decide))
      (gap.storeField 152 4 (by decide))
  have port : InputPort s call (j + 1) (coreAMD64SignatureHashBase + 947) bytes seq := by
    refine h.prepare path site fs top ?_ (by decide) (obj.trans ctx)
      ⟨txPtr, nextIndex, bx.trans script, r13.trans ctx⟩ frame below ?_ ?_ ?_ ?_
    · rw [mem, sequenceFrame, writerLink, Scan.read_eight]
    all_goals rw [src, len]
    · exact readable (by decide)
    · exact separate (by decide) (by decide) (by decide)
    · exact separate (by decide) (by decide) (by decide)
    have item := (h.source.fields.2.input j active).1
    have link : DisjointRead (hashSP - 8) 8 (hashSP + 144) 4 :=
      separate (by decide) (by decide) (by decide)
    apply item.sequence_copy
    rw [mem, sequenceFrame, link.read_store, readWriterWord, inputRecord, item.2.2.1]
    simp [resize]
  exact h.write port fits scratch

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
