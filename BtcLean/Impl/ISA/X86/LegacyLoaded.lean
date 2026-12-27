import BtcLean.Impl.ISA.X86.LegacyAgree
import BtcLean.Impl.ISA.X86.WitnessLoaded

/-!
  # Every legacy spend on x86-64 in one concrete memory

  The caller is the fixed program image of `WitnessLoaded` with the
  transaction, both scripts, the witness and the registers of the call.

  Checked claims:
  * For every legacy spend in this memory the call returns the judgment of
    `scriptCheck` and stores the code of the reference error.
  * The only conditions on the machine are those on the outside functions and
    on the room that the allocator has.
-/

namespace BtcLean.Impl.ISA.X86.ScriptHash.Loaded

open BtcLean.Impl.ISA.Core.SecpParse (Faithful)
open BtcLean.Impl.ISA.Core.WitnessLoader (LoadedInput)
open BtcLean.Impl.ISA.Spend (LegacySpend)
open BtcLean.Secp256k1 (Point)
open Verify.SequencePool (permissions)

variable {flags : Script.Flags} {f : Flags} {coins : List Coin} {i : Nat} {tx : Tx}
  {input : TxIn} {coin : Coin} {encode : Point → Vector UInt8 64}
  {pair : Nat → Nat → Vector UInt8 64} {H : Heap (Data permissions)} {lib : Library}

/-- Any legacy spend, with any allocator that does not hand out the caller's
memory. -/
theorem served_legacy (functions : Outside permissions H lib encode pair)
    (faithful : Faithful encode pair)
    (held : Reserved H (witnessCaller flags f i tx input coin).mem)
    (room : H.room (witnessCaller flags f i tx input coin).mem
      (0 + legacyRequests input.scriptSig.code.val coin.output.scriptPubKey.code.val))
    (spent : LoadedInput coins i tx input coin)
    (legacy : LegacySpend none flags coins i tx input coin) :
    Served permissions lib (Judged flags coins i tx input coin)
      (witnessCaller flags f i tx input coin) :=
  agree_legacy (services functions faithful held spent.small) (witnessFixed functions spent held)
    (witnessMain spent held) ⟨spent.ordered, spent.selected, spent.spent, rfl, rfl, rfl⟩
    (witnessEntry spent held room) legacy
    fun _ done => .done (.of_none ⟨done.site.pc, done.site.top,
      done.value.trans (by split_ifs <;> rfl), done.status⟩)

end BtcLean.Impl.ISA.X86.ScriptHash.Loaded
