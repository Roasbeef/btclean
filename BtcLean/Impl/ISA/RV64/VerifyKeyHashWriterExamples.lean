import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterWitness
import BtcLean.Impl.ISA.Spend.LegacyHashAllVerdict

/-!
  # RV64 version write for both ordinary signing examples

  The two tests differ at signature verification. They agree on
  the actual request and its four bytes in the SHA-256 receiver.
  Neither test assumes that the binary has finished signing.

  Checked claims:
  * The two SIGHASH_ALL examples reach the same count branch.
  * The independent tests on the reached operands have opposite results.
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

/-- The original checker supplies the expected test, then writes
version one and reaches the input count test with four pending bytes. -/
def ExampleVersion (f : Fixture) (verdict : Bool) : Prop :=
  ∃ entry call out, SelectedHash f.tx 2 f.coin f.hash f.signature.data 1 entry ∧
    localTest entry = verdict ∧
    Request [] [1, 0, 0, 0] (coreRV64SignatureHashBase + 254) call ∧
    ShaReply.argument call.mem (call.regs 11) (call.regs 12) = [1, 0, 0, 0] ∧
    Reply call out ∧ out.pc = coreRV64SignatureHashBase + 254 ∧
    out.regs 19 = 0 ∧ Core.Sha.Buffered out.mem context [1, 0, 0, 0] ∧
    readLE out.mem (context + 96) 8 = 4

private theorem versionOf {f : Fixture} {verdict : Bool} (fields : AllFields f)
    (test : Script.scriptCheck .none allCoins 2 f.tx = verdict)
    (version : f.tx.body.version = 1) : ExampleVersion f verdict := by
  obtain ⟨⟨b, weight, member⟩, ordered, spent, _, _, _, last, _, _⟩ := fields
  obtain ⟨entry, a, call, out, origin, localCheck, choice, start, request, _, reply, pc,
    mode, _, rest⟩ :=
    existsVersion_of_weight weight member ordered f.selected spent f.seq f.pk f.size f.same
      f.good last (fun h => (by decide : ¬ Script.Sighash.isSingle (1 : UInt8).toUInt32) h.1)
  have arg := request.input.2
  have stream := rest.stream
  rw [version] at request arg stream
  exact ⟨entry, call, out, origin, localCheck.trans test, request, arg, reply, pc, mode,
    stream, stream.count⟩

/-- Both ordinary examples reach the version write with the same
bytes. The independent check accepts only the original signature. -/
theorem versionExamples : ExampleVersion signedAll true ∧ ExampleVersion invalidAll false :=
  ⟨versionOf signedAll_fields signedAll_accepts rfl,
    versionOf invalidAll_fields invalidAll_rejects rfl⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter
