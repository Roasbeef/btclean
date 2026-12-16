import BtcLean.Impl.ISA.X86.VerifyUnlockCountWitness
import BtcLean.Impl.ISA.Spend.LegacyHashAllVerdict

/-!
  # Both method-one P2PKH fixtures at the input count

  The two signatures differ in the last byte of the second scalar.
  Their independent Script tests differ, but the reached writer has
  the same five-byte prefix on both paths.

  Checked claims:
  * The signed and altered inputs reach the same count return with
    version one and three inputs.
  * The scalar slices at 252, 253 and 32768 agree with the wire codec.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate Segment)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Eval.Compact
open Core.Legacy (checker transaction BodyAt)
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address array : Word} {m heap : Memory}
  {v u t d ctor back call out : State} {tx : Tx} {input : TxIn} {i : Nat} {coin : Coin}
  {n : Nat} {bytes data : List UInt8} {start s w next : State} {scratch : Memory}

open Spend.LegacyHashExample BtcLean.Serialize

/-- Both count boundaries and the largest permitted input count
give the canonical bytes in their actual local argument slices. -/
theorem compactBoundaryBytes (m heap : Memory) (link : Word) :
    ShaReply.argument (writeMem m compactBase (compactBase + 6) 1 252 link)
        (compactBase + 6) 1 = [252] ∧
    let tag := ShaReply.argument (writeMem m compactBase (compactBase + 7) 1 253 link)
      (compactBase + 7) 1
    let data := fun n => ShaReply.argument
      (writeMem heap compactBase (compactBase + 10) 2 (word n) link) (compactBase + 10) 2
    tag ++ data 253 = [253, 253, 0] ∧ tag ++ data 32768 = [253, 0, 128] := by
  refine ⟨(compactDirect (n := 252) m link (by decide)).trans rfl, ?_⟩
  dsimp only
  erw [compactMarker m link false, compactPayload heap link 253 false,
    compactPayload heap link 32768 false]
  exact ⟨rfl, rfl⟩

/-- The actual path on a fixture returns with its first five signing
bytes buffered. The bit here describes the functional signature test. -/
def CountExample (f : Fixture) (ok : Bool) : Prop :=
  ∀ scratch first second, ∃ ptr address array v u t d ctor back call s start out,
    VersionWritten f.tx 2 f.coin f.hash f.signature.data f.key.data ptr address array
      v u t d ctor back call scratch s ∧
    CountWritten f.tx 2 f.hash f.signature.data s start out first second ∧
    decisionTest d = ok ∧ out.pc = coreAMD64SignatureHashBase + 2130 ∧ out.regs 5 = 3 ∧
    readLE out.mem (writerContext + 96) 8 = 5 ∧
    Core.Sha.Buffered out.mem writerContext [1, 0, 0, 0, 3]

/-- Each of the signed and altered transactions reaches the actual count
return. Their five-byte writer prefixes agree and their expected Script
verdicts differ. -/
theorem countExamples : CountExample signedAll true ∧ CountExample invalidAll false := by
  have reached (f : Fixture) (ok : Bool) (fields : AllFields f)
      (expected : Script.scriptCheck .none allCoins 2 f.tx = ok)
      (count : f.tx.body.inputs.val.length = 3)
      (prefixBytes : Core.Legacy.inputPrefix f.tx.body 1 = [1, 0, 0, 0, 3]) :
      CountExample f ok := by
    obtain ⟨⟨b, weight, member⟩, order, coin, _, _, _, last, _⟩ := fields
    intro scratch first second
    obtain ⟨ptr, address, array, v, u, t, d, ctor, back, call, s, start, out, prior,
        written, bit, site, rbp, live, len, _⟩ :=
      existsCount_of_weight weight member order f.selected coin f.seq f.pk f.size f.same
        f.good last scratch first second
    have data := live.prefixBytes
    rw [prefixBytes] at data len
    rw [count] at rbp
    exact ⟨ptr, address, array, v, u, t, d, ctor, back, call, s, start, out, prior,
      written, bit.trans expected, site, rbp, len, data⟩
  exact ⟨reached signedAll true signedAll_fields signedAll_accepts rfl rfl,
    reached invalidAll false invalidAll_fields invalidAll_rejects rfl rfl⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
