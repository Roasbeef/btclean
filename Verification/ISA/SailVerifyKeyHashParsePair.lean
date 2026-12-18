import SailVerifyKeyHashPublicKey

/-!
  # Paired SEC1 and compact signature parsing

  Checked claims:
  * All client segments around the three parser replies use
    the same reached key, signature prefix and scalar copies.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.SpendImages
open VerifySequencePool (Images permissions respond)
open VerifySequenceFixture (live regs)
open VerifyWitness (fill sp)
open VerifySplitFixture (memory)
open VerifySplitFixture.KeyHash
open CoreSequence (Across PairedPath PairedRun checked paired)

set_option maxRecDepth 65536

open BtcLean.Secp256k1

variable {s t u v w a b c d e f g j k l n o out : State}
  {left right signature key : List UInt8} {encode : Point → Vector UInt8 64}
  {sig : Nat → Nat → Vector UInt8 64} {ok : Bool}

/-- The key parser, DER initializer and final compact reply
stay on one measured path through the checked parser return. -/
def ParsedPair (encode : Point → Vector UInt8 64) (sig : Nat → Nat → Vector UInt8 64)
    (signature key left right : List UInt8) (s v t out : State) : Prop :=
  AtPubParse key s v t ∧ PublicRequest key t ∧ PairedPath s v ∧ PairedPath v t ∧
    ∃ w a b c d e f g, PublicReply encode t w ∧ AtDer encode signature key v t w a ∧
      PairedPath w a ∧ AtCompact a b ∧ PairedPath a b ∧
      CompactReply b c ∧ PairReply sig b c ∧
      AfterLeft left right a c d ∧ AfterRight left right a d e ∧
      AtPair left right a e f ∧ PairedSig c f ∧ PairReply sig f g ∧
      ParsedDer encode sig key left right v t a g out ∧
      SigReturn g out ∧ Loaded permissions Images out.mem

/-- All three replies supplied by the original parser run retain
the actual links and pair the client up to the restored verifier. -/
theorem parsePair (images : Loaded permissions Images s.mem)
    (run : PairRun encode sig signature key left right s v t out) :
    ParsedPair encode sig signature key left right s v t out := by
  obtain ⟨start, req, w, a, b, c, d, e, f, g, reply, entry, init, clear, zero, first, second,
    filled, answer, done⟩ := run
  obtain ⟨dispatch, prologue, here⟩ := publicKey images start req
  obtain ⟨der, initPath, after⟩ := initializePair here req entry init clear
  obtain ⟨both, ready⟩ := scalars after first second filled
  obtain ⟨_, _, _, effect⟩ := id answer
  have saved := parserImages ready filled.request.scratch.2.2 filled.request.dest effect
  exact ⟨start, req, dispatch, prologue, w, a, b, c, d, e, f, g, reply, entry, der, init,
    initPath, clear, zero, first, second, filled, both, answer, done, ending saved .refl done.path⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.parsePair

end BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash
