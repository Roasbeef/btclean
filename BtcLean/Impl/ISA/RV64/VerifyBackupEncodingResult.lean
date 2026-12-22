import BtcLean.Impl.ISA.RV64.VerifyBackupEncodingSite
import BtcLean.Impl.ISA.RV64.VerifyKeyHashHelperReads
import BtcLean.Impl.ISA.RV64.VerifyKeyHashBip66Outcome

/-!
  # The RV64 signature encoding decision from the matching pair

  The signature call saves a link and an interpreter frame. The deletion
  proof preserves those registers, so the failure continuation returns to
  the actual caller. An allowed encoding dispatches to the virtual checker.

  Checked claims:
  * The same call reaches exactly the branch selected by the independent rule.
  * The reached state contains the original operands and the computed script code.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Scan (Framed)
open VerifyWitness (sp away)
open VerifySequencePool (permissions)
open Verify
open BtcLean.Script (Flags)
open KeyHash (HandlerHistory Compared PairRemoved AfterPair Decided AtCompare)

set_option maxRecDepth 65536

variable {m heap : Memory} {s t u v w z out call reply result : State}
  {sig hash left right : List UInt8} {flags : Flags} {signature key : Script.Token}
  {array ptr address fresh : Word} [supplied : Core.CallerMemory (BitVec 64)]

open KeyHash (Entered AtEncoding)

/-- The returned error and the virtual call are distinct instructions
selected by the signature and the admitted consensus flags. -/
def EncodingResult (flags : Flags) (hash left right : List UInt8) (ptr address array : Word)
    (first site result : State) : Prop :=
  if KeyHash.Bip66.allowed flags left then
    KeyHash.Bip66.EnteredChecker flags hash left right ptr address array first.regs site result
  else KeyHash.Bip66.Rejected flags hash left right ptr address array first.regs site result

/-- Both outcomes extend the original CHECKSIG entry through the deletion
scan and the independent signature encoding check. -/
theorem HashEntry.encodingResult
    (h : HashEntry flags sig hash signature key ptr address array fresh s t)
    (seq : Spend.PushSequence sig [signature, key])
    (size : hash.length = 20)
    (done : DigestReturn flags signature.data key.data ptr address array fresh t out)
    (pub : Published flags hash signature.data key.data ptr address array fresh s t out w)
    (start : Entered hash [(ptr, signature.data), (address, key.data)] array 4 4
      (0x10000 + 25) 172 2240 z (lockingFrame flags s w)) :
    ∃ first site result, AtEncoding hash signature.data key.data ptr address array z first site
        (lockingFrame flags s w) ∧
      EncodingResult flags hash signature.data key.data ptr address array first site result := by
  obtain ⟨first, site, reached⟩ := h.encodingSite seq size done pub start
  have bound := (seq.bounds signature (by simp)).2
  obtain ⟨invoked, _, fixed⟩ := reached.preserved bound
  have even : first.regs 1 &&& ~~~1 = first.regs 1 := by
    rw [invoked.args.2.1]
    decide
  have proof := KeyHash.Bip66.checkOrReturn (flags := flags) reached.pc reached.live reached.memory
    invoked.args.2.2.1 even fixed size bound
  refine ⟨first, site, ?_⟩
  unfold EncodingResult
  split at proof <;> rename_i choice
  · obtain ⟨q, entered⟩ := proof
    exact ⟨q, reached, by rw [ite_eq_left choice]; exact entered⟩
  obtain ⟨q, rejected⟩ := proof
  exact ⟨q, reached, by rw [ite_eq_right choice]; exact rejected⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
