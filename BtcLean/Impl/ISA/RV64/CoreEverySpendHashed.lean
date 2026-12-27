import BtcLean.Impl.ISA.RV64.CoreAssumedExample
import BtcLean.Impl.ISA.RV64.CoreEverySpendLoaded
import BtcLean.Impl.ISA.RV64.CoreHashedRun

/-!
  # Every spend on RV64 with the linked hash functions

  The caller's memory also has the block functions of the hashes. VerifyScript
  and all hash functions below it run from the linked code.

  Checked claims:
  * `served_hashed`: for every spend in this memory the call returns the
    judgment of `scriptCheck` and stores the code of the reference error. The
    library has no contract for SHA-256, SHA-1 or RIPEMD-160.
  * `exists_hashed`: there are outside functions for which this holds.

  Limit: the memory has room for the sizes in `LoadedInput` and `SpentLimits`.
-/

namespace BtcLean.Impl.ISA.RV64.CoreScriptHash.Loaded

open BtcLean.Impl.ISA.Core.SecpParse (Faithful pointBytes pairBytes faithful_example)
open BtcLean.Impl.ISA.Core.TaprootLoader (SpentLimits)
open BtcLean.Impl.ISA.Core.WitnessLoader (LoadedInput)
open BtcLean.Secp256k1 (Point)
open CoreSpend (Data)
open Wide

variable {flags : Script.Flags} {coins : List Coin} {i : Nat} {tx : Tx} {input : TxIn}
  {coin : Coin} {encode : Point → Vector UInt8 64} {pair : Nat → Nat → Vector UInt8 64}
  {H : Heap (Data permissions)} {F : Flight H} {lib : Library}

/-- Every spend with the linked hash functions, with any allocator that does not
hand out the caller's memory. -/
theorem served_hashed (h : Assumed permissions H F lib encode pair)
    (faithful : Faithful encode pair)
    (held : Reserved H (tapCaller flags coins i tx input coin).mem)
    (room : H.room (tapCaller flags coins i tx input coin).mem
      (0 + everyRequests flags input.scriptSig.code.val coin.output.scriptPubKey.code.val
        (tx.inputWitness i)))
    (spent : LoadedInput coins i tx input coin) (outputs : SpentLimits (coins.map Coin.output))
    (needs : flags.witness = true → flags.p2sh = true) :
    Leads permissions lib (tapCaller flags coins i tx input coin)
      (Judged flags coins i tx input coin) :=
  h.hashed (hash_program spent.small) fun _ raise functions keys =>
    served_every raise functions keys faithful held room spent outputs needs

/-- For every spend there are outside functions that meet the remaining
contracts, and with them the call returns the judgment. -/
theorem exists_hashed (spent : LoadedInput coins i tx input coin)
    (outputs : SpentLimits (coins.map Coin.output))
    (needs : flags.witness = true → flags.p2sh = true) :
    ∃ (H : Heap (Data permissions)) (F : Flight H) (lib : Library),
      Assumed permissions H F lib pointBytes pairBytes ∧
      Leads permissions lib (tapCaller flags coins i tx input coin)
        (Judged flags coins i tx input coin) := by
  obtain ⟨H, F, lib, raise, functions, cover, held, room⟩ :=
    outsideTaproot (tapCaller flags coins i tx input coin).mem pointBytes pairBytes
  have all := Assumed.extend raise functions cover
  exact ⟨H, F, _, all, served_hashed all faithful_example held (room _ (every_room spent)) spent
    outputs needs⟩

end BtcLean.Impl.ISA.RV64.CoreScriptHash.Loaded
