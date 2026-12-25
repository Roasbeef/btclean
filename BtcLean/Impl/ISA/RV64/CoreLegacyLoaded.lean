import BtcLean.Impl.ISA.RV64.CoreLegacyAgree
import BtcLean.Impl.ISA.RV64.CoreWitnessLoaded

/-!
  # Every legacy spend on RV64 in one concrete memory

  The caller is the fixed program image of `CoreWitnessLoaded` with the
  transaction, both scripts, the witness and the registers of the call.

  Checked claims:
  * If every opcode has a proof, the call returns the judgment of
    `scriptCheck` and stores the code of the reference error, for every
    legacy spend in this memory.
  * The only conditions on the machine are those on the outside functions and
    on the room that the allocator has.
-/

namespace BtcLean.Impl.ISA.RV64.CoreScriptHash.Loaded

open BtcLean.Impl.ISA.Core.SecpParse (Faithful)
open BtcLean.Impl.ISA.Core.WitnessLoader (LoadedInput)
open BtcLean.Impl.ISA.Spend (LegacySpend)
open BtcLean.Secp256k1 (Point)
open CoreEval (OpcodeRuns)
open CoreSpend (Data)

variable {flags : Script.Flags} {coins : List Coin} {i price : Nat} {tx : Tx} {input : TxIn}
  {coin : Coin} {encode : Point → Vector UInt8 64} {pair : Nat → Nat → Vector UInt8 64}
  {H : Heap (Data permissions)} {lib : Library}

/-- Any legacy spend, with any allocator that does not hand out the caller's
memory, if every opcode has a proof. -/
theorem served_legacy (functions : Outside permissions H lib encode pair)
    (faithful : Faithful encode pair)
    (held : Reserved H (witnessCaller flags i tx input coin).mem)
    (room : H.room (witnessCaller flags i tx input coin).mem
      (0 + legacyRequests price input.scriptSig.code.val coin.output.scriptPubKey.code.val))
    (spent : LoadedInput coins i tx input coin) (proved : ∀ op, OpcodeRuns price op)
    (legacy : LegacySpend flags coins i tx input coin) :
    Served permissions lib (Judged flags coins i tx input coin)
      (witnessCaller flags i tx input coin) :=
  agree_legacy (services functions faithful held spent.small) (witnessFixed functions spent held)
    (witnessMain spent held) ⟨spent.ordered, spent.selected, spent.spent, rfl, rfl, rfl⟩
    (witnessEntry held room) proved legacy
    fun _ done => .done ⟨done.site.pc, done.site.top, done.value, done.status⟩

end BtcLean.Impl.ISA.RV64.CoreScriptHash.Loaded
