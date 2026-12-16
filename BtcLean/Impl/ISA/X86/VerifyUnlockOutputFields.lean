import BtcLean.Impl.ISA.X86.VerifyUnlockOutputWrite

/-!
  # The amount and CompactSize prefix of a Core output

    The amount argument is an eight-byte stack copy. The script size is
  measured independently from the 40-byte output record. Each field
  appends to the same live SHA state.

  Checked claims:
  * Write reads exactly the encoded amount of the selected original output.
  * CompactSize reads the active script size and restores the output writer at +66.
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

variable {body : TxBody} {mid : State} {work : Nat → Fin 4 → Memory} {extra : Memory}

variable {size : hash.length = 20}

open Eval.RowWriter

open Core.Legacy (OutputAt)

/-- The local eight-byte word supplies the amount from the original
output, even after the SHA return link was pushed. -/
theorem RowLive.amount (h : RowLive body i coin j bytes s)
    (pc : s.pc = coreAMD64OutputWriterBase + 37)
    (receiver : s.regs 7 = s.regs 5) (count : s.regs 2 = 8)
    (source : OutputSource body i coin m)
    (copied : readLE s.mem rowSP 8 = readLE m (rowAddress j) 8)
    (fits : bytes.length + (Codec.encode (body.outputs.val[j]'h.active).value).length < 2 ^ 64)
    (scratch : Memory) :
    let data := Codec.encode (body.outputs.val[j]'h.active).value
    ∃ out, RowWrite s out (coreAMD64OutputWriterBase + 45) bytes data scratch ∧
      out.pc = coreAMD64OutputWriterBase + 45 ∧ RowFrame s.mem out.mem ∧
      RowLive body i coin j (bytes ++ data) out := by
  obtain ⟨code, ex⟩ := h.source.images.1
  obtain ⟨_, call, path, step⟩ := Eval.RowWriter.amount (f := s.flags) (fs := s.fsBase)
    code ex h.kept.1 receiver count (writable (by decide) (by decide)) (by decide)
  rw [← pc] at path
  apply h.write path step (by decide) (readable (by decide))
    (separate (by decide) (by decide) (by decide))
    (separate (by decide) (by decide) (by decide)) _ fits scratch
  apply (source.fields.2.output j h.active).1.amount_copy
  have gap : DisjointRead (rowSP - 8) 8 rowSP 8 := separate (by decide) (by decide) (by decide)
  rw [step.2.2.1, gap.read_store]
  exact copied

/-- A nested CompactSize call with both possible scratch replies. -/
def RowLength (s out : State) (n : Nat) (bytes : List UInt8) (first second : Memory) : Prop :=
  ∃ call, CheckedTrace permissions s call ∧
    readLE call.mem rowLink 8 = coreAMD64OutputWriterBase + 66 ∧
    CompactRun call out n bytes first second true

/-- The measured four-byte size field is readable at offset 36 of the row. -/
theorem RowLive.readSize (h : RowLive body i coin j bytes s) :
    UserSpan permissions.readable (s.regs 3 + 28) 4 := by
  rw [h.args.1, BitVec.add_assoc]
  exact (rowReadable (h.active.trans_le h.source.limits.outputs)).field 36 4 (by decide)

/-- Decoding the external size and calling CompactSize appends precisely
the original script length to the amount prefix. -/
theorem RowLive.length (h : RowLive body i coin j bytes s)
    (pc : s.pc = coreAMD64OutputWriterBase + 45)
    (fits : bytes.length + 5 < 2 ^ 64) (first second : Memory) :
    let n := (body.outputs.val[j]'h.active).scriptPubKey.code.val.length
    ∃ out, RowLength s out n bytes first second ∧
      out.pc = coreAMD64OutputWriterBase + 66 ∧ RowFrame s.mem out.mem ∧
      RowLive body i coin j (bytes ++ CompactSize.encode (UInt64.ofNat n)) out := by
  intro n
  obtain ⟨code, ex⟩ := h.source.images.1
  obtain ⟨size, _, bound, _⟩ := h.script
  obtain ⟨_, call, path, step⟩ := lengthCall (f := s.flags) (fs := s.fsBase)
    code ex h.kept.1 size bound h.readSize (writable (by decide) (by decide)) (by decide)
  rw [← pc] at path
  obtain ⟨push, prior, slot⟩ := h.push step
  have entry : CompactEntry call n bytes true := by
    obtain ⟨site, fs, _, top, writer, arg, _⟩ := step
    obtain ⟨_, _, _, _, _, tls, df⟩ := h.kept
    refine ⟨(h.source.after push.outer).writers, site, ⟨top, ?_⟩,
      ⟨fs.trans tls, path.direction.trans df⟩, ⟨writer.trans h.args.2, arg⟩,
      ⟨bound, ?_⟩, prior⟩
    · change (readLE call.mem rowLink 8).toNat < 2 ^ 47
      rw [slot]
      decide
    split <;> omega
  obtain ⟨out, run⟩ := entry.run first second
  obtain ⟨_, done⟩ := run.exit
  have frame := RowFrame.compact done.frame
  exact ⟨out, ⟨call, path, slot, run⟩, done.caller.1.trans slot, push.trans frame,
    h.after step frame done.kept done.caller.2 done.thread done.data⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
