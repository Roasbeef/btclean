import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterOutputThrough

/-!
  # One RV64 output from the loop test to its successor

  The caller increments both output cursors before the call. The
  writer must preserve both registers and return the exact stream
  for the next original output. The last comparison exits to lock time.

  Checked claims:
  * A checked row uses the current input to the output writer.
  * Each response advances the stream by that original output.
  * The comparison retains the next position or selects the exit.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access readable writable executable imageIndex)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)
open Core.Legacy (transaction HeaderAt caller)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {s t u v w : State}
variable {body : TxBody} {i j : Nat} {bytes hash signature : List UInt8}
  {entry : State}

open BtcLean.Serialize
open Spend
variable {tx : Tx} {coin : Coin} {input : TxIn}

variable {P Q : State → Prop} {n : Nat} {size : hash.length = 20}


/-- The output cursor and receiver agree on the next original row. -/
def AtOutput (entry : State) (body : TxBody) (j : Nat) (bytes : List UInt8) (s : State) : Prop :=
  OutputPosition body j s ∧ OutputLive entry body bytes s

/-- A row executes its checked caller, all nested calls and the
linked comparison after the callee restores the loop registers. -/
def OutputStep (bytes : List UInt8) (x : TxOut) (s : State) (next : State → Prop) : Prop :=
  ∃ call, CheckedTrace permissions s call ∧ OutputThrough bytes x call fun back =>
    ∃ out, CheckedTrace permissions back out ∧ next out

/-- Every following path starts at the end of this row's comparison. -/
theorem OutputStep.extend {x : TxOut} (h : OutputStep bytes x s P)
    (step : ∀ {out}, P out → Q out) : OutputStep bytes x s Q := by
  obtain ⟨call, run, wrote⟩ := h
  refine ⟨call, run, wrote.extend ?_⟩
  rintro back _ ⟨out, path, post⟩
  exact ⟨out, path, step post⟩

/-- Some joint execution reaches the next loop position. -/
theorem OutputStep.witness {x : TxOut} (h : OutputStep bytes x s P) : ∃ out, P out := by
  obtain ⟨_, _, wrote⟩ := h
  obtain ⟨_, _, out, _, result⟩ := wrote.witness
  exact ⟨out, result⟩

/-- Each current output is serialized once. The return comparison
uses the advanced cursors and the original output count. -/
theorem AtOutput.step (h : AtOutput entry tx.body j (outputBytes tx.body i j hash signature size) s)
    (image : ImageAt (supplied := caller tx i coin) hash entry.mem)
    (guard : readLE entry.mem 0x6028 8 = 0xc0ffee)
    (limits : TxLimits tx.body) (selected : tx.body.inputs.val[i]? = some input)
    (active : j < tx.body.outputs.val.length) :
    OutputStep (outputBytes tx.body i j hash signature size) tx.body.outputs.val[j] s
      (AtOutput entry tx.body (j + 1) (outputBytes tx.body i (j + 1) hash signature size)) := by
  let supplied := caller tx i coin
  have header := (Core.Legacy.fields limits selected
    ((h.2.writes.image image).keepsCaller size)).2.toHeaderAt
  obtain ⟨call, path, pc, link, ctx, amount, obj, regs, live, mem⟩ :=
    h.2.rowCall image size limits active h.1 header
  rw [← mem] at amount
  have bound : (outputBytes tx.body i j hash signature size).length ≤ 2 ^ 24 :=
    SerializerOutputs.bound limits size j
  have write := writeOutput (live.writes.image image) size (live.writes.guard guard)
    limits selected active live.stream (bound.trans (by decide)) pc link live.base.1 ctx amount obj
  refine ⟨call, path, write.extend ?_⟩
  intro back post _
  have next := live.advance post.kept post.changes post.stream
  have cursor : OutputRegs (j + 1) back.regs := by
    have kept := post.kept
    unfold ParserKept at kept
    simpa (disch := decide) only [OutputRegs, kept] using regs
  have bytes_eq :
      outputBytes tx.body i (j + 1) hash signature size =
        sizedOutput (outputBytes tx.body i j hash signature size) tx.body.outputs.val[j] ++
          tx.body.outputs.val[j].scriptPubKey.code.val :=
    Core.Legacy.outputs_step (i := i) (LegacyInputs.keyHashScript hash signature size) active
  rw [← bytes_eq] at next
  exact next.rowBack image size limits active post.pc cursor

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter
