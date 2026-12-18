import SailVerifyKeyHashParserBranches

/-!
  # A paired witness for either signing route

  Checked claims:
  * The witness contains the actual branch, caller
    and measured x10 bytes from a single admitted run.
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
variable {next : Next}

/-- One admitted signing execution connects the handler entry
to the measured checker return for the original method. -/
def Arrival (tx : Tx) (i : Nat) (coin : Coin) (input : TxIn) (hash : List UInt8)
    (token key : Script.Token) (method : UInt8) (ok : Bool) (ptr address array : Word)
    (t w x : State) : Prop :=
  let supplied := caller tx i coin
  if isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i then
    ∃ fresh, ∃ h out last s : State,
      @Observed supplied input.scriptSig.code.val hash token.data key.data
        ptr address array fresh h out last ∧
      @AtHandler supplied hash token.data key.data ptr address array last s ∧
      SingleCall tx i coin hash token.data key.data method ok ptr address array s t w x
  else ∃ s entry atHash,
    Writer.Arrival tx i input coin hash token key method ok ptr address array s t w entry atHash x

/-- Each paired signing proof admits an actual path from the
selected caller to its original post-hash continuation. -/
theorem Through.witness
    (run : Through tx i coin input hash token key method ok next) :
    ∃ ptr address array t w x,
      Arrival tx i coin input hash token key method ok ptr address array t w x ∧
      next ptr address array t w x := by
  let supplied := caller tx i coin
  unfold Through at run
  dsimp only at run
  split at run <;> rename_i arm
  · obtain ⟨ptr, address, array, fresh, h, out, last, s, obs, start, t, w, x, path, more⟩ :=
      @ThroughHandler.witness supplied _ _ _ _ _ run
    refine ⟨ptr, address, array, t, w, x, ?_, more⟩
    dsimp only [Arrival]
    rw [ite_eq_left arm]
    exact ⟨fresh, h, out, last, s, obs, start, path⟩
  obtain ⟨size, full⟩ := run
  obtain ⟨ptr, address, array, s, t, w, entry, atHash, x, arrival, more⟩ :=
    Writer.ThroughHash.arrival full
  refine ⟨ptr, address, array, t, w, x, ?_, more⟩
  dsimp only [Arrival]
  rw [ite_eq_right arm]
  exact ⟨s, entry, atHash, arrival⟩

/-- The checker reads its measured digest through x10 and
returns to the selected signature test for either branch. -/
theorem Arrival.read
    (run : Arrival tx i coin input hash token key method ok ptr address array t w x) :
    ShaReply.argument x.mem (x.regs 10) 32 =
      (Script.Sighash.legacy (Spend.keyHashCode hash token.data) tx i method.toUInt32).bytes ∧
      returnedTest x = ok := by
  let supplied := caller tx i coin
  dsimp only [Arrival] at run
  split at run
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, fields⟩ := run
    exact fields
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, result⟩ := run
  exact result.2.2.2

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Parser.Through.witness
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Parser.Arrival.read

end BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Parser
