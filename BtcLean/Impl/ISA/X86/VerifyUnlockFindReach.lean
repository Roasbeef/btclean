import BtcLean.Impl.ISA.X86.VerifyUnlockFindSaved

/-!
  # The first comparison in the linked signature deletion routine

    Each matched input has a real call from the previous builder RET.
  Keep all the original execution choices. The comparison here tests
  the prevector size and does not yet compare pattern bytes.

  Checked claims:
  * Every admissible service choice reaches the same representation test.
  * A concrete path with these two script objects and saved frame exists.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open VerifyWitness (sp)
open Eval.Deletion
open BtcLean.Impl.Btcd.RiscV (storeLE)
open BtcLean.Impl.ISA.RV64 (Span)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {m : Memory} {ptr address array : Word}
  {v u entry s t z stub back done out : State}

open Eval.InlineInsert

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
variable {y x : State} {n : Nat} {link slot src dst : Word}

open Core.SequencePool (signatureBuffer)
variable {buffer : Word} {last first middle after : State}

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- A matching key reaches the measured FindAndDelete size comparison
on the same checked path as the complete canonical push. -/
theorem reachFindMeasure {input : TxIn} {coin : Coin} {signature key : Script.Token}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash) :
    ComparedThrough input.scriptSig.code.val hash signature.data key.data
      (fun array ptr address _ target u => ∃ data s t done last first after,
        BuiltPush hash signature.data key.data ptr address array data target u s t done last ∧
        FindMeasured (Script.pushEncoding signature.data).length last first after ∧
        FindObjects hash signature.data data after.mem ∧ FindSaved last.regs after.mem) := by
  apply (reachSignaturePush seq pk size same).extend
  intro array ptr address fresh call result target invoked before u site released
  rintro ⟨data, s, t, done, last, built⟩
  have limit := (seq.bounds signature (by simp)).2
  obtain ⟨first, after, path⟩ := built.measure size limit
  exact ⟨data, s, t, done, last, first, after, built, path,
    path.inputs (built.objects limit) size, path.saved⟩

/-- A matching spend admits a concrete execution to the checked size
test in the linked deletion helper. -/
theorem existsFindMeasure {input : TxIn} {coin : Coin} {signature key : Script.Token}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash) :
    ∃ array ptr address target u data s t done last first after,
      BuiltPush hash signature.data key.data ptr address array data target u s t done last ∧
      FindMeasured (Script.pushEncoding signature.data).length last first after ∧
      FindObjects hash signature.data data after.mem ∧ FindSaved last.regs after.mem := by
  obtain ⟨array, ptr, address, _, target, u, path⟩ := (reachFindMeasure seq pk size same).witness
  exact ⟨array, ptr, address, target, u, path⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
