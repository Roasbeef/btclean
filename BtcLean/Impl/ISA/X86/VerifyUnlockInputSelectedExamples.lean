import BtcLean.Impl.ISA.X86.VerifyUnlockInputSelectedWitness
import BtcLean.Impl.ISA.Spend.LegacyHashAllVerdict

/-!
  # Both method-one fixtures at the signing script

  These callers serialize two empty scripts and two complete
  sequences before the outpoint of the third input.

  Checked claims:
  * Both fixtures arrive with 123 bytes buffered, a looping index
    of two and the matching saved signing index.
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

variable {body : TxBody} {mid : State}

open Spend.LegacyHashExample

/-- All earlier calls lead to a selected outpoint and the same signing
prefix on the three-input transaction. -/
def SelectedPointExample (f : Fixture) (ok : Bool) : Prop :=
  ∀ scratch first second work, ∃ ptr address array v u t d ctor back call s start out y,
    VersionWritten f.tx 2 f.coin f.hash f.signature.data f.key.data ptr address array
      v u t d ctor back call scratch s ∧
    CountWritten f.tx 2 f.hash f.signature.data s start out first second ∧
    SelectedPoint f.tx.body 2 f.coin f.input f.hash f.signature.data f.size out y work ∧
    decisionTest d = ok ∧ y.pc = coreAMD64SignatureHashBase + 397 ∧ y.regs 14 = 2 ∧
    (readLE y.mem (hashSP + 24) 4).truncate 32 = 2 ∧
    readLE y.mem (writerContext + 96) 8 = 123 ∧
    Core.Sha.Buffered y.mem writerContext (allPreimage.take 123)

/-- Both transactions reach the same 123-byte writer prefix. Their
independent Script tests differ. -/
theorem selectedPointExamples :
    SelectedPointExample signedAll true ∧ SelectedPointExample invalidAll false := by
  have reached (f : Fixture) (ok : Bool) (fields : AllFields f)
      (expected : Script.scriptCheck .none allCoins 2 f.tx = ok)
      (len : (Core.Legacy.inputPrefix f.tx.body 1).length = 5)
      (bound : f.signature.data.length = 71)
      (same : Script.Sighash.legacyPreimage (Script.payToPubKeyHashScript f.hash)
        f.tx.body 2 1 = allPreimage) : SelectedPointExample f ok := by
    obtain ⟨⟨block, weight, member⟩, order, coin, _, _, _, last, _⟩ := fields
    intro scratch first second work
    obtain ⟨ptr, address, array, v, u, t, d, ctor, back, call, s, start, out, y, prior,
        written, point, bit, site, walk, chosen, count, live, _⟩ :=
      existsSelectedPoint_of_weight weight member order f.selected coin f.seq f.pk f.size f.same
        f.good last scratch first second work
    rw [len] at count live
    have ne : f.signature.data ≠ f.hash := fun h => by
      rw [h, f.size] at bound
      contradiction
    rw [Spend.keyHashCode, ite_eq_right ne, same] at live
    exact ⟨ptr, address, array, v, u, t, d, ctor, back, call, s, start, out, y, prior,
      written, point, bit.trans expected, site, walk, chosen, count, live⟩
  exact ⟨reached signedAll true signedAll_fields signedAll_accepts rfl (by decide +kernel) rfl,
    reached invalidAll false invalidAll_fields invalidAll_rejects rfl
      (by decide +kernel) all_preimages.1⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
