import SailVerifyKeyHashPublic

/-!
  # A connected witness for the paired public return

  Checked claims:
  * The admitted calls lead through both public returns and the
    restored caller sees the decision and matching script status.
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

open Core.Legacy (caller)
open Core.SecpParse (Pair32 Faithful)
open BtcLean.Secp256k1

variable {hash signature key left right : List UInt8} {encode : Point → Vector UInt8 64}
  {sig : Nat → Nat → Vector UInt8 64} {ok : Bool}
  {ptr address array : Word} {s t u v w x p n o z : State}
  {tx : Tx} {i : Nat} {coin : Coin} {input : TxIn} {sign pub : Script.Token}
  {coins : List Coin} {block : BtcLean.Block} {method : UInt8}
  {next : Word → Word → Word → State → Prop}

/-- The same paired execution witnesses the entire path from
the supplied input to the published byte and public result. -/
def PublicRun (encode : Point → Vector UInt8 64) (sig : Nat → Nat → Vector UInt8 64)
    (tx : Tx) (i : Nat) (input : TxIn) (coin : Coin) (hash : List UInt8)
    (sign pub : Script.Token) (method : UInt8) (left right : List UInt8) (ok : Bool)
    (final : State) : Prop :=
  let supplied := caller tx i coin
  ∃ ptr address array z,
    ResultTrace encode sig tx i input coin hash sign pub method left right ok
      ptr address array z ∧
    @PublicExit supplied hash sign.data pub.data ptr address array ok z final

/-- Admissible replies exist through both returns, ending with
the actual ABI result and script status in the original caller. -/
theorem Public.witness
    (run : Public encode sig tx i input coin hash sign pub method left right ok) :
    ∃ final,
      PublicRun encode sig tx i input coin hash sign pub method left right ok final ∧
      final.pc = 0x6200 ∧ GetOp.Restored regs final.regs ∧
      final.regs 10 = (if ok then 1 else 0) ∧
      (readLE final.mem 0x4000 4).truncate 32 = (if ok then 0 else 2) := by
  let supplied := caller tx i coin
  obtain ⟨ptr, address, array, z, path, final, exit⟩ := ThroughResult.witness run
  exact ⟨final, ⟨ptr, address, array, z, path, exit⟩, exit.2⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Public.witness

end BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash
