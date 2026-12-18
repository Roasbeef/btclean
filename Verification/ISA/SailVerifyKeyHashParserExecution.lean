import SailVerifyKeyHashParserOutcome

/-!
  # One paired execution at the public return

  Checked claims:
  * The chosen signing route, parser branch and ordinary
    caller response all share the measured digest, public
    Boolean and error word in one execution.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Parser

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.SpendImages
open VerifySequencePool (Images permissions respond)
open VerifySequenceFixture (live regs)
open VerifyWitness (fill sp)
open VerifySplitFixture (memory)
open VerifySplitFixture.KeyHash
open CoreSequence (Across PairedPath PairedRun checked paired)

open BtcLean.Secp256k1
open Tokenizer (word)

set_option maxRecDepth 65536

open Core.Legacy (caller)
open Core.SequencePool (headers payload)
open BtcLean.Secp256k1
open Core.SecpParse (LaxFields Faithful)
open VerifySplitFixture.KeyHash.LegacyWriter
open Script.Sighash (isSingle)

variable {tx : Tx} {input : TxIn} {i : Nat} {coin : Coin}
  {coins : List Coin} {block : BtcLean.Block} {method : UInt8} {token key : Script.Token}
  {hash signature bytes left right : List UInt8} {encode : Point → Vector UInt8 64}
  {sig : Nat → Nat → Vector UInt8 64} {ok : Bool} {pad skip : Nat}
  {ptr address array : Word} {s t w x a v p n o z final entry : State}
  {size : hash.length = 20}

/-- The reached caller records a paired verification or the
corresponding measured parse failure on this same input. -/
def Execution (encode : Point → Vector UInt8 64) (sig : Nat → Nat → Vector UInt8 64)
    (tx : Tx) (i : Nat) (coin : Coin) (input : TxIn) (hash : List UInt8)
    (token key : Script.Token) (method : UInt8) (ok : Bool) (x final : State) : Prop :=
  if Spend.keyParses key.data ∧ (Der.parseLax token.data.dropLast).isSome then
    PublicRun encode sig tx i coin input hash token key method ok x final
  else ok = false ∧ RejectedRun encode tx i coin input hash token key method x final

/-- Every outcome has a consistent reply sequence through the
actual service calls. The selected checker sees the independent
digest and the public caller observes the verdict and status. -/
theorem Outcome.witness
    (run : Outcome encode sig tx i coin input hash token key method ok) :
    ∃ x final,
      Execution encode sig tx i coin input hash token key method ok x final ∧
      ShaReply.argument x.mem (x.regs 10) 32 =
        (Script.Sighash.legacy (Spend.keyHashCode hash token.data) tx i method.toUInt32).bytes ∧
      final.pc = 0x6200 ∧ GetOp.Restored regs final.regs ∧
      final.regs 10 = (if ok then 1 else 0) ∧
      (readLE final.mem 0x4000 4).truncate 32 = (if ok then 0 else 2) := by
  unfold Outcome at run
  split at run <;> rename_i branch
  · obtain ⟨x, out, path, words⟩ := run.witness
    exact ⟨x, out, by rw [Execution, ite_eq_left branch]; exact path, words⟩
  obtain ⟨rfl, reject⟩ := run
  obtain ⟨x, out, path, words⟩ := reject.witness
  exact ⟨x, out, by rw [Execution, ite_eq_right branch]; exact ⟨rfl, path⟩, words⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Parser.Outcome.witness

end BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Parser
