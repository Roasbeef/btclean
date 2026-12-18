import SailVerifyKeyHashDispatch

/-!
  # The script object at the paired RV64 checker entry

  Checked claims:
  * The checker receives the exact script code with each
    signature push deleted and all other bytes retained.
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

variable [Core.CallerMemory (BitVec 64)]
variable {sig hash signature key : List UInt8} {ptr address array fresh : Word}
  {s t v z : State} {P Q : Word → Word → Word → State → Prop}

open Tokenizer (word)
variable {w : State}

/-- The script object in the actual argument register of the
checker yields the independently deleted locking code. -/
theorem CheckerCall.script (run : CheckerCall hash signature key ptr address array s t w) :
    ShaReply.argument w.mem (w.regs 13) (readLE w.mem (w.regs 13 + 28) 4) =
      Spend.keyHashCode hash signature := by
  have checker := run.2.1
  obtain ⟨_, _, _, _, arg, _⟩ := checker.args
  rw [arg, BitVec.add_assoc]
  have code := checker.memory.code
  have bound := code.bound
  apply ShaReply.reads checker.memory.length (by omega)
  simpa [lockAt, word] using code.contents

/-- The handler and both encoding tests reach the indirect call
with the checker pointer, both vectors and the actual script bytes
for every admitted response to the earlier comparison. -/
theorem reachCheckerCall {input : TxIn} {coin : Coin} {sigToken keyToken : Script.Token}
    (seq : Spend.PushSequence input.scriptSig.code.val [sigToken, keyToken])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 keyToken.data = hash) :
    ThroughHandler input.scriptSig.code.val hash sigToken.data keyToken.data
      fun ptr address array z => ∃ t w,
        CheckerCall hash sigToken.data keyToken.data ptr address array z t w ∧
        ShaReply.argument w.mem (w.regs 13) (readLE w.mem (w.regs 13 + 28) 4) =
          Spend.keyHashCode hash sigToken.data := by
  apply (liftHandler size (reachChecker seq pk size same)).extend
  rintro ptr address array s z arrived ⟨t, w, call⟩
  have result := checkerCall arrived.2.2.2 call
  exact ⟨t, w, result, result.script⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.CheckerCall.script
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.reachCheckerCall

end BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash
