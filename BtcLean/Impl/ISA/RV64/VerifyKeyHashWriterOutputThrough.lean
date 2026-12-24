import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterLockingThrough

/-!
  # A complete RV64 output serialization

  One checked output path consists of the copied amount, a nested
  CompactSize call and the optional locking bytes. The caller resumes
  only after the common epilogue has restored the loop registers.

  Checked claims:
  * Every permitted sequence of replies supports the continuation.
  * A concrete sequence returns with the entire amount and script.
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
variable {body : TxBody} {i j : Nat} {bytes script : List UInt8}
  {entry : State} {p : Word} {x : TxOut}
open BtcLean.Serialize
variable {ptr : Word} {n : Nat} {code : List UInt8}
variable {P Q : State → Prop} {tx : Tx} {coin : Coin} {input : TxIn}


/-- The stream after the amount and the nested count, before the
writer tests whether to submit the payload. -/
def sizedOutput (bytes : List UInt8) (x : TxOut) : List UInt8 :=
  bytes ++ Codec.encode x.value ++ CompactSize.encode (UInt64.ofNat x.scriptPubKey.code.val.length)

/-- Each amount response reaches the nested size writer. Each size
response reaches the same script and returns to the outer loop. -/
def OutputThrough (bytes : List UInt8) (x : TxOut) (s : State) (next : State → Prop) : Prop :=
  WriteThrough bytes (Codec.encode x.value) (coreRV64OutputWriterBase + 42) s fun back =>
    ∃ call, CheckedTrace permissions back call ∧
      CompactThrough (bytes ++ Codec.encode x.value) x.scriptPubKey.code.val.length
        (coreRV64OutputWriterBase + 66) call
        (fun counted => LockingThrough s (sizedOutput bytes x) x.scriptPubKey.code.val
          counted next) true

/-- The caller may continue from the checked epilogue with all
three fields appended to the earlier prefix. -/
theorem OutputThrough.extend (h : OutputThrough bytes x s P)
    (step : ∀ {out}, OutputPost s (sizedOutput bytes x ++ x.scriptPubKey.code.val) out →
      P out → Q out) : OutputThrough bytes x s Q := by
  apply WriteThrough.extend h
  rintro back ⟨call, run, counted⟩
  exact ⟨call, run, counted.extend fun _ after => after.extend step⟩

/-- The amount, size and optional script have a joint execution to
a concrete return with the complete output in the receiver. -/
theorem OutputThrough.witness (h : OutputThrough bytes x s P) :
    ∃ out, OutputPost s (sizedOutput bytes x ++ x.scriptPubKey.code.val) out ∧ P out := by
  obtain ⟨_, _, _, _, _, _, _, counted⟩ := WriteThrough.witness h
  obtain ⟨_, _, after⟩ := counted.witness
  exact after.witness

/-- For any active output, the linked writer appends its amount
and original locking script, including when that script is empty. -/
theorem writeOutput (image : ScriptImage (supplied := caller tx i coin) script s.mem)
    (size : script.length ≤ 10000) (guard : readLE s.mem 0x6028 8 = 0xc0ffee)
    (limits : Spend.TxLimits tx.body) (selected : tx.body.inputs.val[i]? = some input)
    (active : j < tx.body.outputs.val.length) (stream : Core.Sha.Buffered s.mem context bytes)
    (bound : bytes.length ≤ 2 ^ 24)
    (pc : s.pc = coreRV64OutputWriterBase) (ret : s.regs 1 = coreRV64SignatureHashBase + 1168)
    (top : s.regs 2 = hashFrame) (ctx : s.regs 10 = context)
    (amount : s.regs 11 = readLE s.mem (outputRow j) 8) (obj : s.regs 12 = outputRow j + 8) :
    OutputThrough bytes tx.body.outputs.val[j] s (fun _ => True) := by
  let supplied := caller tx i coin
  have rows := (Core.Legacy.fields limits selected (image.keepsCaller size)).2
  let x := tx.body.outputs.val[j]
  have width : (Codec.encode x.value).length = 8 := encodeBitVecLE_length _ _
  obtain ⟨call, run, live, request⟩ := submitAmount image size guard pc top ctx amount obj
    (rows.output j active).1 stream (by omega)
  refine ⟨call, run, request, ?_⟩
  intro back reply
  obtain ⟨after, work⟩ := live.returned request reply
  have source := lockingSource limits active (Core.Legacy.fields limits selected
    ((work.changes.writes.image image).keepsCaller size)).2
  obtain ⟨start, path, frame, ready⟩ := work.sizeCall image size guard after source
    (by rw [List.length_append, width]; omega)
  refine ⟨start, path, (ready.run (frame.changes.writes.image image) size).extend ?_⟩
  intro counted post _
  have wrote := frame.advance post.kept post.changes post.stream
  have current := lockingSource limits active (Core.Legacy.fields limits selected
    ((wrote.changes.writes.image image).keepsCaller size)).2
  apply wrote.locking image size guard top ret post.pc current
  have script : x.scriptPubKey.code.val.length ≤ 2 ^ 20 := current.bound
  have count := CompactSize.encode_length_le (UInt64.ofNat x.scriptPubKey.code.val.length)
  change (sizedOutput bytes x).length + x.scriptPubKey.code.val.length < 2 ^ 64
  rw [sizedOutput, List.length_append, List.length_append, width]
  omega

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter
