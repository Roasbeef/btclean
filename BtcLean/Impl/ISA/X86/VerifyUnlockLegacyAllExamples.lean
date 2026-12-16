import BtcLean.Impl.ISA.X86.VerifyUnlockLegacyAllReach
import BtcLean.Impl.ISA.X86.VerifyUnlockTrailerExamples

/-!
  # Two ordinary signature digest returns

    The two transactions differ only in one scalar unit of the signature.
  Both checked return paths publish the same measured digest. Testing
  the two actual shortened signatures against those bytes distinguishes
  the independent Script results.

  Checked claims:
  * Both calls return the fixed digest at the checker's actual +393 continuation.
  * The functional checks there give true for the signed pair and false for the changed pair.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate Segment)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Eval.LegacyHash
open Core.Legacy (checker transaction BodyAt)
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address array : Word} {m heap : Memory}
  {v u t d ctor back call out : State} {tx : Tx} {input : TxIn} {i : Nat} {coin : Coin}
  {j n : Nat} {bytes data : List UInt8} {start s y next : State} {scratch first second : Memory}

open BtcLean.Serialize

variable {body : TxBody} {mid : State} {work : Nat → Fin 4 → Memory} {extra : Memory}

variable {size : hash.length = 20}

variable {link : Word} {r fin done : State} {rows : Nat → Fin 4 → Memory}
  {tag script lock method : Memory}

open Core.SequencePool (payload)

variable {choices : LegacyScratch} {sig pub : Script.Token} {coins : List Coin}
  {b : BtcLean.Block}

open Spend.LegacyHashExample

/-- Every scratch family reaches the ordinary digest in RAX at the
checker continuation, with the expected independent test result. -/
def LegacyAllExample (f : Fixture) (expected : Bool) : Prop :=
  ∀ choices, ∃ array ptr address v u t d ctor back call s r y,
    LegacyAllReturn f.tx 2 f.input f.coin f.hash f.signature.data f.key.data f.size
      ptr address array choices v u t d ctor back call s r y ∧
    t.pc = coreAMD64SignatureHashBase ∧ r.pc = coreAMD64SignatureHashBase + 1107 ∧
    Returns permissions r (· = y) ∧ y.pc = coreAMD64CheckECDSASignatureBase + 393 ∧
    ShaReply.argument y.mem (y.regs 0) 32 = allDigest ∧ returnedTest y = expected

/-- Both reached RAX pointers yield the same fixed double SHA digest.
The functional checks distinguish the valid and invalid signed pairs. -/
theorem legacyAllExamples :
    LegacyAllExample signedAll true ∧ LegacyAllExample invalidAll false := by
  have reached (f : Fixture) (ok : Bool) (fields : AllFields f)
      (expected : Script.scriptCheck .none allCoins 2 f.tx = ok)
      (bound : f.signature.data.length = 71)
      (same : Script.Sighash.legacyPreimage (Script.payToPubKeyHashScript f.hash)
        f.tx.body 2 1 = allPreimage) : LegacyAllExample f ok := by
    obtain ⟨⟨block, weight, member⟩, order, coin, _, _, _, last, _⟩ := fields
    intro choice
    obtain ⟨array, ptr, address, v, u, t, d, ctor, back, call, s, r, y, route, site, guard,
        ret, pc, digest, _, _, verdict⟩ :=
      existsLegacyAll_of_weight weight member order f.selected coin f.seq f.pk f.size f.same
        f.good last choice
    have valid := (List.getElem?_eq_some_iff.mp f.selected).choose
    have ne : f.signature.data ≠ f.hash := fun h => by
      rw [h, f.size] at bound
      contradiction
    rw [Script.Sighash.legacy_eq_digest _ _ valid (fun bad => Bool.noConfusion bad),
      Spend.keyHashCode, ite_eq_right ne, same, all_digest] at digest
    exact ⟨array, ptr, address, v, u, t, d, ctor, back, call, s, r, y,
      route, site, guard, ret, pc, digest, verdict.trans expected⟩
  exact ⟨reached signedAll true signedAll_fields signedAll_accepts (by decide +kernel) rfl,
    reached invalidAll false invalidAll_fields invalidAll_rejects
      (by decide +kernel) all_preimages.1⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
