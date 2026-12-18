import SailVerifyKeyHashParserBranchWitness

/-!
  # The public continuation after a successful lax parse

  Checked claims:
  * The same verifier, caller and signatures supply a
    paired return on every admissible verification run,
    regardless of width or numeric overflow.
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

/-- Every admitted parser, normalization and verification run
reaches the same resumed caller with that verification result. -/
def Accepted [supplied : Core.CallerMemory (BitVec 64)]
    (encode : Point → Vector UInt8 64) (sig : Nat → Nat → Vector UInt8 64)
    (hash signature bytes left right : List UInt8) (pad skip : Nat)
    (ok : Bool) (ptr address array : Word) (t w x : State) : Prop :=
  ∃ v p, Lax.Verified encode sig signature bytes left right pad skip x v p ok ∧
    ∀ n o, Lax.Returned encode sig signature bytes left right pad skip x v p n o ok →
      Verified encode sig signature bytes left right pad skip x v p n o ok ∧
      ∃ final, Exit hash signature bytes ok ptr address array t w o final

/-- A matching parseable key and actual lax signature fields
supply the paired verification path for every allowed reply.
The returned Boolean can be either true or false. -/
theorem accept (rep : Faithful encode sig)
    (ready : Ready tx i coin hash signature bytes method ok ptr address array t w x)
    (size : hash.length = 20) (shape : Spend.HasKeyShape bytes) (limit : signature.length ≤ 520)
    (good : Spend.keyParses bytes = true)
    (pair : LaxFields signature.dropLast left right pad skip) :
    @Accepted (caller tx i coin) encode sig hash signature bytes left right pad skip
      ok ptr address array t w x := by
  let supplied := caller tx i coin
  obtain ⟨start, images, _, agrees, finish⟩ := ready
  obtain ⟨v, p, run⟩ := Lax.verify start rep size shape limit good pair
  rw [agrees] at run
  refine ⟨v, p, run, ?_⟩
  intro n o actual
  have both := verified images actual
  have back := both.1
  exact ⟨both, finish run.1.1 both.2.2.1 back.pc back.restored back.frame back.result⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Parser.accept

end BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Parser
