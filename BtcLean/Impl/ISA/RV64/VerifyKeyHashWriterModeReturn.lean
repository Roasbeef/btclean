import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterModeSequence

/-!
  # The original sequence write on RV64

  The saved offset addresses the selected source. Advancing the
  loop uses the effective position, which may differ from that source.

  Checked claims:
  * Every allowed write reply reaches the measured loop test.
  * A returning loop with another record has a usable source offset.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter.Modes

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
variable {method : UInt8} {body : TxBody} {i j : Nat} {bytes script signature : List UInt8}
  {entry : State}

open Core.Legacy (inputPrefix)
open BtcLean.Serialize
open Core.Legacy (inputCount inputSource selectedInput)
open BtcLean.Script.Sighash (anyoneCanPay isNone isSingle)

variable {tx : Tx} {coin : Coin} {input : TxIn} {k : Nat}

/-- Either the current position can supply the next outpoint or
the effective vector is exhausted and the output test follows. -/
def Position (entry : State) (body : TxBody) (i j : Nat) (method : UInt8)
    (bytes : List UInt8) (s : State) : Prop :=
  s.pc = (if j < inputCount body method.toUInt32 then coreRV64SignatureHashBase + 312
    else coreRV64SignatureHashBase + 690) ∧
  Cursor entry body i j method bytes s ∧
  (j < inputCount body method.toUInt32 → Offset method i s.mem)

/-- Every sequence write reaches the successor test. No further
record exists on the isolated-input branch after this increment. -/
theorem Cursor.next [Core.CallerMemory (BitVec 64)]
    (h : Cursor entry body i j method bytes s)
    (image : ScriptImage script entry.mem) (size : script.length ≤ 10000)
    (limits : Spend.TxLimits body) (active : j < inputCount body method.toUInt32)
    (pc : s.pc = coreRV64SignatureHashBase + 678) :
    ∃ t, CheckedTrace permissions s t ∧ Position entry body i (j + 1) method bytes t := by
  obtain ⟨loaded, exec⟩ := (h.writes.image image).signatureHash size
  obtain ⟨t, step, site, keep, same⟩ :=
    sequenceBack loaded exec h.regs h.slots limits active
  rw [← pc] at step
  refine ⟨t, step, site, ⟨keep, by rw [same]; exact h.saved, by rw [same]; exact h.slots,
    by rw [same]; exact h.writes, by rw [same]; exact h.stream⟩, ?_⟩
  intro more one
  simp [inputCount, one] at more

/-- A sequence load at the saved original position contributes
the original four bytes to the selected stream. -/
theorem Cursor.writeSequence (h : Cursor entry tx.body i j method bytes s)
    (pc : s.pc = coreRV64SignatureHashBase + 656) (slot : readLE s.mem hashFrame 8 = word (104 * k))
    (image : ScriptImage (supplied := caller tx i coin) script entry.mem)
    (size : script.length ≤ 10000)
    (limits : Spend.TxLimits tx.body) (selected : tx.body.inputs.val[i]? = some input)
    (active : j < inputCount tx.body method.toUInt32)
    (source : k < tx.body.inputs.val.length) (fits : bytes.length + 4 < 2 ^ 64) :
    let x := tx.body.inputs.val[k]
    SequenceThrough bytes x s (Position entry tx.body i (j + 1) method
      (bytes ++ Codec.encode x.sequence)) := by
  intro x
  let seq := Codec.encode x.sequence
  let supplied := caller tx i coin
  have current := h.writes.image image
  have rows := (Core.Legacy.fields limits selected (current.keepsCaller size)).2
  have count : seq.length = 4 := rfl
  have bound := lt_of_lt_of_le source limits.inputs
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
    exact (rows.input k source).1.sequence_copy (wordCopy_read _ _ _)
  refine ⟨t, path, request, ?_⟩
  intro out reply
  obtain ⟨back, _, after⟩ := live.returned request reply
  exact after.next image size limits active back

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter.Modes
