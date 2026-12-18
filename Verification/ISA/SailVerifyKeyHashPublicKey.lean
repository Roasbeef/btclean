import SailVerifyKeyHashScalars

/-!
  # Dispatch from the checker to SEC1 and then DER

  Checked claims:
  * The original verification call and SEC1 request precede
    the exact shortened DER argument and compact initializer.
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

/-- The checked dispatch enters CPubKey::Verify and reaches its
measured SEC1 parser site, preserving all images. -/
theorem publicKey (images : Loaded permissions Images s.mem)
    (start : AtPubParse key s v t) (request : PublicRequest key t) :
    PairedPath s v ∧ PairedPath v t ∧ Loaded permissions Images t.mem := by
  obtain ⟨here, call⟩ := CoreSequence.paired images (checked start.dispatch)
  obtain ⟨kept, follow⟩ := CoreSequence.paired here (checked start.path)
  exact ⟨call (by rw [start.pc]; decide), follow (by rw [request.1.pc]; decide), kept⟩

/-- Every admitted key parser response in this path preserves
the image set for DER entry and the zero compact call. -/
theorem initializePair (images : Loaded permissions Images t.mem)
    (request : PublicRequest key t) (entry : AtDer encode signature key v t w a)
    (init : AtCompact a b) (cleared : CompactReply b c) :
    PairedPath w a ∧ PairedPath a b ∧ Loaded permissions Images c.mem := by
  obtain ⟨_, _, _, reply⟩ := entry.reply
  have after := parserImages images request.1.scratch.2.2 request.1.dest reply
  obtain ⟨here, call⟩ := CoreSequence.paired after (checked entry.path)
  obtain ⟨kept, follow⟩ := CoreSequence.paired here (checked init.path)
  exact ⟨call (by rw [entry.entry.1]; decide), follow (by rw [init.request.pc]; decide),
    parserImages kept init.request.scratch.2.2 init.request.dest cleared.answer⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.publicKey
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.initializePair

end BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash
