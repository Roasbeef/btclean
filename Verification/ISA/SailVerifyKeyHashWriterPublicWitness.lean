import SailVerifyKeyHashWriterArrival

/-!
  # Witnessing paired regular VerifyScript results

  Checked claims:
  * A single caller instantiates all writer and crypto
    responses through the measured Boolean and status.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Writer

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.SpendImages
open VerifySequencePool (Images permissions respond)
open VerifySequenceFixture (live regs)
open VerifyWitness (fill sp)
open VerifySplitFixture (memory)
open VerifySplitFixture.KeyHash
open CoreSequence (Across PairedPath PairedRun checked paired)

open VerifySplitFixture.KeyHash.LegacyWriter
open VerifySplitFixture.KeyHash.LegacyWriter.Modes
open Tokenizer (word)

set_option maxRecDepth 65536

open Core.Legacy (caller)
open BtcLean.Secp256k1
open Core.SecpParse (Pair32 Faithful)

variable {hash signature bytes left right : List UInt8} {encode : Point → Vector UInt8 64}
  {sig : Nat → Nat → Vector UInt8 64} {ok : Bool}
  {ptr address array : Word} {s t u v w x p n o z entry : State}
  {tx : Tx} {i : Nat} {coin : Coin} {input : TxIn} {token key : Script.Token}
  {coins : List Coin} {block : BtcLean.Block} {method : UInt8}
  {size : hash.length = 20} {after : Continuation}

/-- One reached signing state, verifier invocation and interpreter
release lead to this exact paired public result. -/
def PublicRun (encode : Point → Vector UInt8 64) (sig : Nat → Nat → Vector UInt8 64)
    (tx : Tx) (i : Nat) (input : TxIn) (coin : Coin) (hash : List UInt8)
    (token key : Script.Token) (method : UInt8) (left right : List UInt8) (ok : Bool)
    (entry atHash x final : State) : Prop :=
  let supplied := caller tx i coin
  ∃ ptr address array s t w v p n o u z,
    Arrival tx i input coin hash token key method ok ptr address array s t w entry atHash x ∧
    Verified encode sig token.data key.data left right x v p n o ok ∧
    o.pc = coreRV64CheckECDSASignatureBase + 342 ∧ o.regs 10 = (if ok then 1 else 0) ∧
    @Published supplied hash token.data key.data ok ptr address array t w o u z ∧
    z.pc = coreRV64EvalScriptBase + 7352 ∧ z.regs 10 = 1 ∧
    readLE z.mem (Verify.child sp + 202) 1 = (if ok then 1 else 0) ∧
    @PublicExit supplied hash token.data key.data ptr address array ok z final

/-- At least one reply sequence reaches the actual public caller
with its callee-saved registers, result bit and status word. -/
theorem Public.witness
    (run : Public encode sig tx i input coin hash token key method left right ok) :
    ∃ entry atHash x final,
      PublicRun encode sig tx i input coin hash token key method left right ok
        entry atHash x final ∧
      Modes.Sending entry tx.body i method (Modes.message tx.body i hash token.data method)
        atHash ∧
      ShaReply.argument x.mem (x.regs 10) 32 =
        (Script.Sighash.legacy (Spend.keyHashCode hash token.data) tx i method.toUInt32).bytes ∧
      final.pc = 0x6200 ∧ GetOp.Restored regs final.regs ∧
      final.regs 10 = (if ok then 1 else 0) ∧
      (readLE final.mem 0x4000 4).truncate 32 = (if ok then 0 else 2) := by
  let supplied := caller tx i coin
  obtain ⟨_, path⟩ := run
  obtain ⟨ptr, address, array, s, t, w, entry, atHash, x, arrival, v, p, ready, cont⟩ :=
    ThroughHash.arrival path
  obtain ⟨n, o, responses⟩ := ready.witness
  obtain ⟨step, u, z, final, published, exit⟩ := cont n o responses
  have back := published.2.2.1
  refine ⟨entry, atHash, x, final, ⟨ptr, address, array, s, t, w, v, p, n, o, u, z,
    arrival, step, step.1.pc, step.1.result, published, back.pc, back.success,
    back.byte, exit⟩, ?_, ?_, exit.2⟩
  · obtain ⟨_, _, _, _, _, _, _, _, stream, _⟩ := arrival
    exact stream
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, result⟩ := arrival
  exact result.2.2.2.1

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Writer.Public.witness

end BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Writer
