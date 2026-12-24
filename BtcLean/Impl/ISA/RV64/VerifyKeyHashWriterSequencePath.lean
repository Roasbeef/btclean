import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterSequenceCall

/-!
  # RV64 Core writes the original sequence and advances

  The cursor at the sequence call refers to the original row.
  The loop counter and stride advance only after SHA receives
  the four bytes of the same row's sequence.

  Checked claims:
  * The final write appends the original wire sequence.
  * Every permitted reply reaches the correct successor index.
  * Neither successor admits a changed selection or input count.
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
variable {body : TxBody} {i j : Nat} {bytes script signature : List UInt8}
  {entry : State}

open Core.Legacy (inputPrefix)
open BtcLean.Serialize
variable {tx : Tx} {coin : Coin} {input : TxIn}


variable {P Q : State → Prop} {x : TxIn}

/-- At the next input test the active index alone determines
whether the caller proceeds to the output count. -/
def AtRow (entry : State) (body : TxBody) (i j : Nat) (bytes : List UInt8)
    (s : State) : Prop :=
  s.pc = (if j < body.inputs.val.length then coreRV64SignatureHashBase + 312
    else coreRV64SignatureHashBase + 690) ∧ InputCursor entry body i j bytes s

/-- Follow the sequence write through the loop branch. -/
def SequenceThrough (bytes : List UInt8) (x : TxIn) (s : State) (next : State → Prop) : Prop :=
  WriteThrough bytes (Codec.encode x.sequence) (coreRV64SignatureHashBase + 678) s fun back =>
    ∃ out, CheckedTrace permissions back out ∧ next out

/-- Any consequence of the successor holds on the same sequence path. -/
theorem SequenceThrough.extend (h : SequenceThrough bytes x s P)
    (step : ∀ {out}, P out → Q out) : SequenceThrough bytes x s Q := by
  apply WriteThrough.extend h
  rintro back ⟨out, run, done⟩
  exact ⟨out, run, step done⟩

/-- The completed sequence write has a concrete successor. -/
theorem SequenceThrough.witness (h : SequenceThrough bytes x s P) : ∃ out, P out := by
  obtain ⟨_, _, _, _, _, out, _, done⟩ := WriteThrough.witness h
  exact ⟨out, done⟩

/-- The loop writes exactly the sequence of the active original
row, then increments both indices before continuing or exiting. -/
theorem AtSequence.write (site : AtSequence entry tx.body i j bytes s)
    (image : ScriptImage (supplied := caller tx i coin) script entry.mem)
    (size : script.length ≤ 10000)
    (limits : Spend.TxLimits tx.body) (selected : tx.body.inputs.val[i]? = some input)
    (active : j < tx.body.inputs.val.length) (fits : bytes.length + 4 < 2 ^ 64) :
    let x := tx.body.inputs.val[j]
    SequenceThrough bytes x s (AtRow entry tx.body i (j + 1)
      (bytes ++ Codec.encode x.sequence)) := by
  intro x
  obtain ⟨pc, slot, h⟩ := site
  let seq := Codec.encode x.sequence
  let supplied := caller tx i coin
  have current := h.writes.image image
  have rows := (Core.Legacy.fields limits selected (current.keepsCaller size)).2
  have count : seq.length = 4 := rfl
  have bound := lt_of_lt_of_le active limits.inputs
  obtain ⟨mapped, ex⟩ := current.signatureHash size
  obtain ⟨t, path, target, link, ctx, ptr, len, regs, mem⟩ :=
    sequenceCall mapped ex h.regs h.slots rows.toHeaderAt slot bound
  rw [← pc] at path
  have live := h.localStore regs (by rw [mem]; exact sequence_frame _ _)
  have request : Request bytes seq (coreRV64SignatureHashBase + 678) t := by
    refine live.request image size target link ⟨by decide, ex.2.field 678 2 (by decide)⟩
      ctx ptr ?_ ?_ ?_ ?_
    · rw [len, count]
      rfl
    · rwa [count]
    · rw [count]
      exact ⟨readable (by decide), away (by decide), away (by decide)⟩
    rw [mem, len]
    exact (rows.input j active).1.sequence_copy (wordCopy_read _ _ _)
  refine ⟨t, path, request, ?_⟩
  intro out reply
  obtain ⟨back, _, after⟩ := live.returned request reply
  obtain ⟨loaded, exec⟩ := (after.writes.image image).signatureHash size
  obtain ⟨u, step, site, keep, same⟩ :=
    sequenceBack loaded exec after.regs after.slots limits active
  rw [← back] at step
  exact ⟨u, step, site, keep, by rw [same]; exact after.saved,
    by rw [same]; exact after.slots, by rw [same]; exact after.writes,
    by rw [same]; exact after.stream⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter
