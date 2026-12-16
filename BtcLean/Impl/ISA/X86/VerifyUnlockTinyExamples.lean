import BtcLean.Impl.ISA.X86.VerifyUnlockTinyPublic
import BtcLean.Impl.ISA.X86.VerifyUnlockAllWitness
import BtcLean.Impl.ISA.Spend.LegacyHashShortVerdict

/-!
  # Padded and one-byte DER signatures at the x86 public return

  Both signatures spend the same selected coin and use method one.
  The actual measured widths force different copy branches.

  Checked claims:
  * A high scalar preceded by one zero byte accepts. The two single-byte
    scalars reject after successful parsing. Both returns restore the caller.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Core.SecpParse
open Core.SequencePool (payload)
open Eval.PubKey
open BtcLean.Secp256k1 (Point natOfBytes groupOrder)

open Spend.LegacyHashExample
set_option maxRecDepth 65536

/-- The same selected signature feeds the original Script test and
the checked public return, including status and restored registers. -/
def ShortAllExample (f : Fixture) (a b : List UInt8) (x z : Nat) (ok : Bool) : Prop :=
  ShortPair f.signature.data.dropLast a b x z ∧
  Script.scriptCheck .none allCoins 2 f.tx = ok ∧
  PublicAll pointBytes pairBytes f.tx 2 f.input f.coin f.hash f.signature f.key
    (compactField a) (compactField b) ok ∧
  ∀ choices, ∃ out,
    AllPairResult pointBytes pairBytes f.tx 2 f.input f.coin f.hash f.signature.data
      f.key.data (compactField a) (compactField b) choices ok out ∧
    out.pc = 0x5000 ∧ out.fsBase = 0x6000 ∧ GetOp.Restored registers out.regs ∧
    out.regs 0 = answer ok ∧
    (readLE out.mem (registers 9) 4).truncate 32 = (if ok then 0 else 2)

/-- Each short-form fixture admits a checked public return for
every choice of scratch memories with the concrete representations. -/
theorem shortAllExample {f : Fixture} {a b : List UInt8} {x z : Nat} {ok : Bool}
    (fields : ShortAllFields f) (verdict : Script.scriptCheck .none allCoins 2 f.tx = ok)
    (pair : ShortPair f.signature.data.dropLast a b x z)
    (lo : natOfBytes a < groupOrder) (hi : natOfBytes b < groupOrder) :
    ShortAllExample f a b x z ok := by
  obtain ⟨⟨block, weight, member⟩, order, coin, parsed, _, _, last, _⟩ := fields
  have run := reachPublicShortAll_of_weight faithful_example weight member order f.selected coin
    f.seq f.pk f.size f.same f.good parsed last pair lo hi
  rw [verdict] at run
  refine ⟨pair, verdict, run, ?_⟩
  intro choices
  obtain ⟨out, checked, pc, value, status⟩ := run.witness choices
  exact ⟨out, checked, pc, checked.restored.1, checked.restored.2, value, status⟩

/-- The 33-byte second INTEGER has one leading sign byte. The
checked verifier normalizes the high scalar and returns success. -/
theorem paddedAll_public :
    let body := paddedAll.signature.data.dropLast
    ShortAllExample paddedAll ((body.drop 4).take 32) (body.drop 39) 0 1 true := by
  exact shortAllExample paddedAll_fields paddedAll_accepts paddedAll_shape.2.2.2.1
    (by decide +kernel) (by decide +kernel)

/-- Both one-byte INTEGERs take the shortest checked copy and the
well-formed signature still returns false with public status two. -/
theorem tinyAll_public : ShortAllExample tinyAll [1] [1] 0 0 false :=
  shortAllExample tinyAll_fields tinyAll_rejects tinyAll_shape.2
    (by decide +kernel) (by decide +kernel)

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
