import BtcLean.Impl.ISA.X86.VerifyUnlockPointWitness
import BtcLean.Impl.ISA.Spend.LegacyHashAllVerdict

/-!
  # The first serialized outpoint on the two method-one fixtures

  The walker starts at input zero. It keeps the selected index two
  for the script comparison after writing the first outpoint.

  Checked claims:
  * Both fixtures reach the same 41-byte prefix before choosing
    the script for input zero.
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

open Spend.LegacyHashExample

/-- The first outpoint ends at the script comparison with input zero
in the walking register and input two in the saved selection slot. -/
def PointExample (f : Fixture) (ok : Bool) : Prop :=
  ∀ scratch first second a b, ∃ ptr address array v u t d ctor back call s start out y,
    VersionWritten f.tx 2 f.coin f.hash f.signature.data f.key.data ptr address array
      v u t d ctor back call scratch s ∧
    CountWritten f.tx 2 f.hash f.signature.data s start out first second ∧
    FirstPoint f.tx.body 2 f.coin f.hash f.signature.data out y a b ∧
    decisionTest d = ok ∧ y.pc = coreAMD64SignatureHashBase + 709 ∧ y.regs 14 = 0 ∧
    (readLE y.mem (hashSP + 24) 4).truncate 32 = 2 ∧
    readLE y.mem (writerContext + 96) 8 = 41 ∧
    Core.Sha.Buffered y.mem writerContext (allPreimage.take 41)

/-- Both transactions reach the same 41-byte writer prefix. Their
independent Script tests differ. -/
theorem pointExamples : PointExample signedAll true ∧ PointExample invalidAll false := by
  have reached (f : Fixture) (ok : Bool) (fields : AllFields f)
      (expected : Script.scriptCheck .none allCoins 2 f.tx = ok)
      (len : (Core.Legacy.inputPrefix f.tx.body 1).length = 5)
      (bound : f.signature.data.length = 71)
      (same : Script.Sighash.legacyPreimage (Script.payToPubKeyHashScript f.hash)
        f.tx.body 2 1 = allPreimage) : PointExample f ok := by
    obtain ⟨⟨block, weight, member⟩, order, coin, _, _, _, last, _⟩ := fields
    intro scratch first second a b
    obtain ⟨ptr, address, array, v, u, t, d, ctor, back, call, s, start, out, y, prior,
        written, point, bit, site, walk, chosen, count, live, _⟩ :=
      existsPoint_of_weight weight member order f.selected coin f.seq f.pk f.size f.same
        f.good last scratch first second a b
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
