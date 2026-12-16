import BtcLean.Impl.ISA.X86.VerifyUnlockResultReturn
import BtcLean.Impl.ISA.X86.VerifyUnlockSecpSigned
import BtcLean.Impl.ISA.X86.VerifyUnlockCheckerExit

/-!
  # The x86-64 signed input reaches the interpreter's CHECKSIG continuation

  The linked helper observes the verifier's actual byte after
  deleting the temporary signature allocation. It reports execution
  success separately from the signature result written to memory.

  Checked claims:
  * Both Boolean values reach the helper return for the checked verifier path.
  * The signed input yields one in the output slot and EAX at offset 13704.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

variable {epilogue : Option State}

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Core.SequencePool (payload)
open Eval.Checker

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address array : Word}
  {v u entry z back t d y q req : State} {ok : Bool}
  {tx : Tx} {i : Nat} {coin : Coin} {method : UInt8}

open BtcLean.Impl.ISA.Core.SecpParse
open BtcLean.Secp256k1 (Point)

/-- After verification, the original helper receives the checker
result and returns success with that same Boolean stored for CHECKSIG. -/
theorem LegacyHashReturn.resultExit
    (h : LegacyHashReturn tx i coin hash signature key ptr address array method
      v u t d y epilogue)
    (returned : VerifierResult y z ok) (size : hash.length = 20)
    (bound : signature.length ≤ 520) (good : Spend.HasKeyShape key) :
    letI := Core.Legacy.caller tx i coin
    ∃ done, CheckerExit hash signature key ptr address array v u done
      (some (ResultCopy hash signature key ptr address array method v u t z))
        ok epilogue.isSome := by
  let _ := Core.Legacy.caller tx i coin
  obtain ⟨_, _, ran⟩ := h.resultReturn returned size bound good
  exact ran.leave size

open VerifyWitness (sp)
open Spend.LegacyHashExample (signedSingle signedCoins)

/-- The signed third input and the same verification-service history
reach the interpreter at +13704 with a successful helper status, a
true signature byte and the same true independent Script verdict. -/
theorem signedChecker {encode : Point → Vector UInt8 64} {sig : Nat → Nat → Vector UInt8 64}
    (rep : Faithful encode sig) :
    let f := signedSingle
    letI := Core.Legacy.caller f.tx 2 f.coin
    ∃ left right array ptr address v x t d y k z done,
      Pair32 f.signature.data.dropLast left right ∧
      LegacyHashReturn f.tx 2 f.coin f.hash f.signature.data f.key.data
        ptr address array 0x83 v x t d y ∧
      VerifiedTrace encode sig f.signature.data f.key.data left right y k z true ∧
      CheckerExit f.hash f.signature.data f.key.data ptr address array v x done
        (some (ResultCopy f.hash f.signature.data f.key.data ptr address array 0x83 v x t z))
        true ∧
      done.pc = coreAMD64EvalScriptBase + 13704 ∧ done.regs 0 = 1 ∧
      readLE done.mem (sp + 178) 1 = 1 ∧ Script.scriptCheck .none signedCoins 2 f.tx = true := by
  intro f
  let _ := Core.Legacy.caller f.tx 2 f.coin
  obtain ⟨a, c, array, ptr, address, v, x, t, d, y, k, z, pair, route,
    _, _, run, _, _, _, agree⟩ := signedVerified rep
  obtain ⟨done, finish⟩ := route.resultExit run.result f.size
    (f.seq.bounds f.signature (by simp)).2 f.good
  exact ⟨a, c, array, ptr, address, v, x, t, d, y, k, z, done, pair, route, run,
    finish, finish.pc, finish.result.1, finish.result.2, agree⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
