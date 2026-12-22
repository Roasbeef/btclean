import BtcLean.Impl.ISA.X86.VerifySavedPairMethodVerifierFrame
import BtcLean.Impl.ISA.X86.VerifyUnlockDerReply

/-!
  # Both SEC1 replies on the flagged verifier path

  Keep the existing SEC1 service contract. A zero reply returns to
  the checker. A successful reply starts the linked DER routine with
  the shortened signature and the returned key object.

  Checked claims:
  * The selected key determines the code at the verifier test at +138.
  * Each accepted reply retains the digest and caller and follows the corresponding branch.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word readLE)
open BtcLean.Secp256k1 (Point)
open BtcLean.Impl.ISA.Core.SecpParse
open Core.Legacy (image)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address : Word} {method : UInt8}
  {flags : Script.Flags} {origin target u t d r y k b : State}
  {tx : Tx} {i : Nat} {coin : Coin}
  {encode : Point → Vector UInt8 64}

/-- An actual SEC1 reply and the following verifier branch. A parsed
key hands its object to the linked DER routine. Otherwise the verifier
returns zero to the checker. Both paths keep the original caller. -/
structure MethodKeyReply (flags : Script.Flags) (tx : Tx) (i : Nat)
    (hash signature key : List UInt8) (method : UInt8)
    (encode : Point → Vector UInt8 64) (origin y k b : State) : Prop where
  /-- The service replied to the reached request. -/
  reply : PublicReply encode k b
  /-- The verifier resumed at its own SEC1 result test. -/
  test : AtParserTest y b 138
  /-- The low word encodes the independent parser result for this key. -/
  result : (b.regs 0).truncate 32 = BitVec.ofNat 32 (keyCode key)
  /-- The original caller and P2SH copy survived the reply. -/
  caller : CheckCaller flags signature key origin b.mem
  /-- The verifier's digest pointer still reads the independent signing digest. -/
  digest : ShaReply.argument b.mem (b.regs 5) 32 =
    (Script.Sighash.legacy (Spend.keyHashCode hash signature) tx i method.toUInt32).bytes
  /-- Each result takes the appropriate linked path on the original operands. -/
  next : if Spend.keyParses key then
      ∃ e, AtDerEntry signature y b e ∧
        KeyResult encode key 1 (ShaReply.argument e.mem verifySP 64) ∧
        ShaReply.argument e.mem (e.regs 6) (e.regs 2) = signature.dropLast ∧
        CheckCaller flags signature key origin e.mem ∧
        ShaReply.argument e.mem (e.regs 5) 32 =
          (Script.Sighash.legacy (Spend.keyHashCode hash signature) tx i method.toUInt32).bytes
    else
      expectedDigestVerdict y = false ∧
      ∃ z, Returns permissions b (· = z) ∧ VerifyFailed y z ∧
        CheckCaller flags signature key origin z.mem ∧
        readLE z.mem (checkerSP + 184) 8 = Eval.Consensus.argument flags

/-- Every admitted key reply uses the original copied bytes and
returns to the same checker or enters DER with the shortened signature. -/
theorem MethodDigest.keyReply
    (h : MethodDigest flags tx i coin hash signature key ptr address method
      origin target u t d r y)
    (size : hash.length = 20) (bound : signature.length ≤ 520) (good : Spend.HasKeyShape key)
    (call : AtPublicParser key y k) (reply : PublicReply encode k b) :
    MethodKeyReply flags tx i hash signature key method encode origin y k b := by
  let _supplied : Core.CallerMemory (BitVec 64) :=
    ⟨Core.SequenceWitness.install (image tx.body i coin) (tx.inputWitness i).isEmpty⟩
  obtain ⟨test, _, code⟩ := call.resume reply
  obtain ⟨caller, _, digest⟩ := h.retained test.frame
  refine ⟨reply, test, code, caller, ?_, ?_⟩
  · obtain ⟨_, _, _, post⟩ := reply
    rw [post.kept.2.1, call.live.2.1]
    exact digest
  cases parsed : Spend.keyParses key
  · have failed : returnedTest y = false := by
      rw [returnedTest, Core.Legacy.Readback.resultTest,
        Core.Legacy.Readback.readLocalKey good h.keyBytes]
      exact Spend.verifyEncoded_of_failed_parse (.inl parsed)
    obtain ⟨before, z, trace, decoded, step, exit⟩ :=
      call.failed h.memory.source size reply parsed
    obtain ⟨kept, flagsAt, _⟩ := h.retained exit.frame
    refine ⟨?_, z, ⟨before, z, trace, decoded, step, rfl⟩, exit, kept, flagsAt⟩
    simp only [expectedDigestVerdict, failed, Bool.false_and]
  obtain ⟨e, entry⟩ := h.enterDer size bound parsed call reply
  obtain ⟨kept, _, live⟩ := h.retained entry.frame
  refine ⟨e, entry, ?_, ?_, kept, ?_⟩
  · rw [belowKey entry.beforeKey le_rfl]
    exact call.keyObject parsed reply
  · exact ShaReply.reads entry.args.2.2 (by rw [List.length_dropLast]; omega) entry.data.2
  rw [entry.pointers.2.1]
  exact live

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
