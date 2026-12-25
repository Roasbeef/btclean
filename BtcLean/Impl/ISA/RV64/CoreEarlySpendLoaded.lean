import BtcLean.Impl.ISA.RV64.CoreEarlySpendAgree
import BtcLean.Impl.ISA.RV64.CoreWitnessLoaded

/-!
  # Every spend before Taproot on RV64 in one concrete memory

  The caller is the fixed program image of `CoreWitnessLoaded` with the
  transaction, both scripts, the witness and the registers of the call.

  Checked claims:
  * For every spend in this memory that does not follow the Taproot rules the
    call returns the judgment of `scriptCheck` and stores the code of the
    reference error. The scripts may use every opcode.
  * The only conditions on the machine are those on the outside functions and
    on the room that the allocator has.
-/

namespace BtcLean.Impl.ISA.RV64.CoreScriptHash.Loaded

open BtcLean.Impl.ISA.Core.SecpParse (Faithful)
open BtcLean.Impl.ISA.Core.WitnessLoader (LoadedInput)
open BtcLean.Impl.ISA.Spend (EarlySpend)
open BtcLean.Secp256k1 (Point)
open CoreSpend (Data)

variable {flags : Script.Flags} {coins : List Coin} {i : Nat} {tx : Tx} {input : TxIn}
  {coin : Coin} {encode : Point → Vector UInt8 64} {pair : Nat → Nat → Vector UInt8 64}
  {H : Heap (Data permissions)} {lib : Library}

/-- Any spend before Taproot, with any allocator that does not hand out the
caller's memory. -/
theorem served_beforeTaproot (functions : Outside permissions H lib encode pair)
    (faithful : Faithful encode pair)
    (held : Reserved H (witnessCaller flags i tx input coin).mem)
    (room : H.room (witnessCaller flags i tx input coin).mem
      (0 + earlyRequests input.scriptSig.code.val coin.output.scriptPubKey.code.val
        (tx.inputWitness i)))
    (spent : LoadedInput coins i tx input coin) (covered : EarlySpend flags coins i tx input coin) :
    Served permissions lib (Judged flags coins i tx input coin)
      (witnessCaller flags i tx input coin) :=
  agree_beforeTaproot (services functions faithful held spent.small)
    (witnessFixed functions spent held) (witnessCode spent.small) (witnessMain spent held)
    (witnessSpend spent held) ⟨spent.ordered, spent.selected, spent.spent, rfl, rfl, rfl⟩
    (witnessEntry held room) covered
    fun _ done => .done ⟨done.site.pc, done.site.top, done.value, done.status⟩

end BtcLean.Impl.ISA.RV64.CoreScriptHash.Loaded
