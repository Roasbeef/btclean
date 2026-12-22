import RattleVerifyFailure
import RattleVerifyChecker
import BtcLean.Impl.ISA.X86.VerifySavedPairShapePublic

/-!
  # The same reached branch and the same final reply

  The linked theorem quantifies over the state returned by
  sized delete. Keep that state visible through the signature
  case and the three earlier rejection cases.

  Checked claims:
  * Forgetting the last response yields the checked public decision.
  * The Rattle run starts at that response and ends at that same return.
-/

namespace BtcLean.Impl.ISA.X86.Rattle

open BtcLean.Impl.Btcd.RiscV (Word)
open Verify Verify.SequencePool Verify.SequencePool.KeyHash
open Verify.SequencePool.KeyHash.Backup
open VerifyWitness (sp)
open StackCopy (DataAllocation)
open BtcLean.Secp256k1
open BtcLean.Impl.ISA.EvalImages (coreAMD64CheckECDSASignatureBase)
open Core.SequencePool (reader)

set_option maxRecDepth 65536

variable {flags : Script.Flags} {ok yes : Bool} {ptr address : Word}
  {hash signature key : List UInt8} {origin target u back out : State}
  {encode : Point → Vector UInt8 64} {sig : Nat → Nat → Vector UInt8 64}
  {tx : Tx} {i : Nat} {coin : Coin} {size : hash.length = 20} {w : LegacyScratch}

/-- Retain the exact last response inside the reached branch of
the public verifier. The selected boolean, caller and output are
shared by the linked trace and both Rattle decoders. -/
def RetiredPair [Core.CallerMemory (BitVec 64)]
    (encode : Point → Vector UInt8 64) (sig : Nat → Nat → Vector UInt8 64)
    (w : LegacyScratch) (flags : Script.Flags) (tx : Tx) (i : Nat) (coin : Coin)
    (hash signature key : List UInt8) (size : hash.length = 20) (ptr address : Word)
    (origin target u back out : State) (ok yes : Bool) : Prop :=
  let array := Core.SequencePool.headers 4
  if Hash160.hash160 key ≠ hash then
    yes = false ∧ ∃ t endAt,
      BooleanTest hash signature key array ptr address target u t ∧
      Original flags signature key origin t.mem ∧
      Verify.SequencePool.KeyHash.Backup.Rejected flags signature key array ptr address
        origin t endAt ∧
      FailureEnd flags signature key array ptr address endAt back out 11
  else if flags.derSig = true ∧ Der.isStrict signature.dropLast = false then
    yes = false ∧ ∃ endAt,
      EncodingRoute flags hash signature key ptr address origin target u endAt ∧
      Original flags signature key origin endAt.mem ∧
      FailureEnd flags signature key array ptr address endAt back out 23
  else
    (¬ Spend.HasKeyShape key ∧ ok = false ∧ yes = false ∧ ∃ t,
      FalseResult flags hash signature key ptr address array origin target u t ∧
      CheckerEnd flags signature key array t back out 2 false []) ∨
    (Spend.HasKeyShape key ∧ ∃ method t d ret y k z done eval,
      signature.getLast? = some method ∧
      DigestResult flags tx i coin hash signature key ptr address method size w
        origin target u t d ret y ∧
      ParserHistory encode sig signature key y k z ∧
      MethodResult flags tx i hash signature key method origin y z ∧
      z.pc = coreAMD64CheckECDSASignatureBase + 432 ∧ z.regs 4 = checkerSP ∧
      (z.regs 0).truncate 8 = (if ok then 1 else 0) ∧
      VerifiedExit flags hash signature key ptr address array origin target u z done ok ∧
      VerifiedEval flags hash signature key ptr address array origin target u z done eval ok ∧
      DataAllocation (resultRegion array) permissions (reader 20) 20 ∧
      CheckerEnd flags signature key array eval back out (pushStatus ok yes) yes
        (verifiedPayloads ok))

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- Forgetting the extra response state recovers the original
public decision. Every branch runs from that response to that caller. -/
theorem RetiredPair.checked
    (h : RetiredPair encode sig w flags tx i coin hash signature key size
      ptr address origin target u back out ok yes) :
    PairOutcome encode sig w flags tx i coin hash signature key size
      ptr address origin target u out ok yes ∧ RetireRun flags yes back out := by
  rw [RetiredPair] at h
  rw [PairOutcome]
  by_cases wrong : Hash160.hash160 key ≠ hash
  · rw [ite_eq_left wrong] at h ⊢
    obtain ⟨rfl, t, endAt, test, original, rejected, failed⟩ := h
    obtain ⟨freed, decided, run⟩ := failed.checked
    exact ⟨⟨rfl, t, endAt, test, original, rejected, freed, decided⟩, run⟩
  rw [ite_eq_right wrong] at h ⊢
  by_cases bad : flags.derSig = true ∧ Der.isStrict signature.dropLast = false
  · rw [ite_eq_left bad] at h ⊢
    obtain ⟨rfl, endAt, route, caller, failed⟩ := h
    obtain ⟨freed, decided, run⟩ := failed.checked
    exact ⟨⟨rfl, endAt, route, caller, freed, decided⟩, run⟩
  rw [ite_eq_right bad] at h ⊢
  rcases h with ⟨shape, rfl, rfl, t, result, main, path, ⟨deleted, run⟩, decided⟩ |
    ⟨shape, method, t, d, ret, y, k, z, done, eval, last, digest, trace, result, pc, rsp, al,
      exit, frame, data, main, path, ⟨deleted, run⟩, decided⟩
  · exact ⟨.inl ⟨shape, rfl, rfl, t, main, back, result, path, deleted.checked, run.2.1,
      decided⟩, run⟩
  exact ⟨.inr ⟨shape, method, t, d, ret, y, k, z, last, digest, trace, result, pc, rsp, al,
    done, eval, main, back, exit, frame, data, path, deleted.checked, run.2.1,
      decided⟩, run⟩

#assert_axioms RetiredPair
#assert_axioms RetiredPair.checked

end BtcLean.Impl.ISA.X86.Rattle
