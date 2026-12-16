import BtcLean.Impl.ISA.RV64.VerifyKeyHashDeletePass

/-!
  # The RV64 deletion result before publication

  The original two pushes determine the actual result and count at
  the branch after the final read. Copying back the short script and
  returning to the signature helper are separate obligations.

  Checked claims:
  * DeleteScan.complete binds the temporary bytes to findAndDelete.
  * reachDeleteScan supplies the path from the original matching spend.
  * existsDeleteScan supplies an execution for every such spend.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access imageIndex executable)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {n width : Nat}
  {ptr address array : Word} {hash signature key : List UInt8}
  {s t u v w x y z b : State}

open Core.SequencePool (signatureBuffer)

variable {data : Word} {back out : State} {idx len removed : Nat}
  {kept : List UInt8}


open BtcLean.Script (findAndDelete payToPubKeyHashScript pushEncoding)

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The first comparison reaches the end test with precisely the
independent deletion result and the number of matching tokens. -/
theorem DeleteScan.complete (h : DeleteScan hash signature [] data 0 0 198 s t)
    (size : hash.length = 20) (bound : signature.length ≤ 520) :
    ∃ u, DeleteScan hash signature
      (findAndDelete (payToPubKeyHashScript hash) (pushEncoding signature)) data
      25 (Spend.keyHashMatches hash signature).length 536 s u := by
  obtain ⟨a, start⟩ := h.prefix size bound
  rw [Spend.findAndDelete_keyHashCode size, Spend.keyHashCode,
    (Spend.keyHashDeletion_count size bound).1]
  by_cases eq : signature = hash
  · subst signature
    rw [ite_eq_left rfl, ite_eq_left rfl]
    exact start.shortened size
  rw [ite_eq_right eq, ite_eq_right eq]
  exact start.unchanged size bound eq

/-- For a matching key the linked scanner computes the independent
script and match count, retaining the real call path and both input objects. -/
theorem reachDeleteScan {input : TxIn} {coin : Coin} {signature key : Script.Token}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (matchKey : Hash160.hash160 key.data = hash) :
    CheckSigThrough input.scriptSig.code.val hash signature.data key.data
      (fun ptr address array s => ∃ data t b out a last,
        BuiltPush hash signature.data key.data ptr address array data s t b out ∧
        AtDelete array out a ∧ DeleteScan hash signature.data
          (findAndDelete (payToPubKeyHashScript hash) (pushEncoding signature.data)) data
          25 (Spend.keyHashMatches hash signature.data).length 536 a last) := by
  apply (reachDeleteTest seq pk size matchKey).extend
  rintro ptr address array s _ ⟨data, t, b, out, a, test, h, call, path, frame, pc, regs, view⟩
  have start : DeleteScan hash signature.data [] data 0 0 198 a test :=
    ⟨path, frame, pc, regs, view, by simp⟩
  obtain ⟨last, result⟩ := start.complete size (seq.bounds signature (by simp)).2
  exact ⟨data, t, b, out, a, last, h, call, result⟩

/-- Every matching pair of nonempty pushes admits a concrete execution
through the last read with the correct temporary script and count. -/
theorem existsDeleteScan {input : TxIn} {coin : Coin} {signature key : Script.Token}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (matchKey : Hash160.hash160 key.data = hash) :
    ∃ ptr address array s data t b out a last,
      BuiltPush hash signature.data key.data ptr address array data s t b out ∧
      AtDelete array out a ∧ DeleteScan hash signature.data
        (findAndDelete (payToPubKeyHashScript hash) (pushEncoding signature.data)) data
        25 (Spend.keyHashMatches hash signature.data).length 536 a last :=
  (reachDeleteScan seq pk size matchKey).witness

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
