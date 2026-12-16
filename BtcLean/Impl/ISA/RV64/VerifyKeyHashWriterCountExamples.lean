import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterCountWitness
import BtcLean.Impl.ISA.Spend.LegacyHashAllVerdict

/-!
  # The RV64 signing count in two ordinary spends

  Both calls must hash the complete five-byte prefix. The caller
  reloads the size from its own slot, while the SHA receiver
  retains the count byte just after the version.

  Checked claims:
  * The deeper output frame gives the same encodings through one MiB.
  * The positive and negative examples both reach the first input.
  * Both receivers hold exactly the four version bytes and 03.
  * The measured width changes occur at 253 and 65536.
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

open Spend.LegacyHashExample
open Core.Legacy (inputPrefix)

/-- Both the caller slot and the receiver hold the three-input
count, while the local checker operands give the expected test. -/
def ExampleCount (f : Fixture) (verdict : Bool) : Prop :=
  ∃ entry out, SelectedHash f.tx 2 f.coin f.hash f.signature.data 1 entry ∧
    localTest entry = verdict ∧ AtInputs f.tx.body 2 1 entry out ∧
    out.pc = coreRV64SignatureHashBase + 274 ∧
    readLE out.mem (hashFrame + 24) 8 = 3 ∧ readLE out.mem (context + 96) 8 = 5 ∧
    Core.Sha.bufferedBytes out.mem context = [1, 0, 0, 0, 3]

private theorem countOf {f : Fixture} {verdict : Bool} (fields : AllFields f)
    (test : Script.scriptCheck .none allCoins 2 f.tx = verdict)
    (version : f.tx.body.version = 1) : ExampleCount f verdict := by
  obtain ⟨⟨b, weight, member⟩, ordered, spent, _, _, _, last, _, _⟩ := fields
  obtain ⟨entry, _, _, _, out, origin, localCheck, _, _, _, _, ready, _⟩ :=
    existsCount_of_weight weight member ordered f.selected spent f.seq f.pk f.size f.same
      f.good last (fun h => (by decide : ¬ Script.Sighash.isSingle (1 : UInt8).toUInt32) h.1)
  have length : f.tx.body.inputs.val.length = 3 := ordered.symm
  have count := ready.count
  have stream := ready.live.stream
  change readLE out.mem (hashFrame + 24) 8 = word f.tx.body.inputs.val.length at count
  change Core.Sha.Buffered out.mem context (inputPrefix f.tx.body 1) at stream
  rw [Core.Legacy.inputPrefix_all, version, length] at stream
  rw [length] at count
  exact ⟨entry, out, origin, localCheck.trans test, ready, ready.pc, count,
    stream.count, stream.pendingBytes⟩

/-- Both ordinary spends reach +274 with the same signing prefix
and opposite independent verdicts for their checker operands. -/
theorem countExamples : ExampleCount signedAll true ∧ ExampleCount invalidAll false :=
  ⟨countOf signedAll_fields signedAll_accepts rfl,
    countOf invalidAll_fields invalidAll_rejects rfl⟩

/-- Reading the actual stores across both width changes gives the
one-byte, FD and FE encodings, including the maximal input count. -/
theorem compactBoundaryBytes (m heap : Memory) :
    let first := fun n => ShaReply.argument
      (storeLE 1 m (firstSlot n) (firstByte n)) (firstSlot n) 1
    let rest := fun n => ShaReply.argument
      (storeLE (payloadSize n) heap (payloadSlot n) (word n))
        (payloadSlot n) (word (payloadSize n))
    first 252 = [252] ∧ first 253 ++ rest 253 = [253, 253, 0] ∧
      first 32768 ++ rest 32768 = [253, 0, 128] ∧
      first 65535 ++ rest 65535 = [253, 255, 255] ∧
      first 65536 ++ rest 65536 = [254, 0, 0, 1, 0] := by
  simp only [first_argument, payload_argument]
  decide +kernel

/-- From the output writer's deeper frame, the local count slots
give canonical bytes at zero and both size boundaries, through
the maximum script length admitted by the transaction bound. -/
theorem nestedBoundaryBytes (m heap : Memory) :
    let first := fun n => ShaReply.argument
      (storeLE 1 m (firstSlot n true) (firstByte n)) (firstSlot n true) 1
    let rest := fun n => ShaReply.argument
      (storeLE (payloadSize n) heap (payloadSlot n true) (word n))
        (payloadSlot n true) (word (payloadSize n))
    first 0 = [0] ∧ first 252 = [252] ∧ first 253 ++ rest 253 = [253, 253, 0] ∧
      first 65535 ++ rest 65535 = [253, 255, 255] ∧
      first 65536 ++ rest 65536 = [254, 0, 0, 1, 0] ∧
      first 1048576 ++ rest 1048576 = [254, 0, 0, 16, 0] := by
  simp only [first_argument, payload_argument]
  decide +kernel

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter
