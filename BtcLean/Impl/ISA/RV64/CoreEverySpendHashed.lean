import BtcLean.Impl.ISA.RV64.CoreAssumedExample
import BtcLean.Impl.ISA.RV64.CoreEverySpendLoaded
import BtcLean.Impl.ISA.RV64.CoreHashedRun

/-!
  # Every spend on RV64 with the linked hash functions

  The caller's memory also has the block functions of the hashes. VerifyScript
  and all hash functions below it run from the linked code.

  Checked claims:
  * `served_hashed_cached`: for every spend in this memory the call returns the
    judgment of the checker and stores the code of the reference error. The
    checker may have a signature cache. The library has no contract for
    SHA-256, SHA-1 or RIPEMD-160.
  * `served_hashed`: without a signature cache this is the judgment of
    `scriptCheck`.
  * `exists_hashed_cached`, `exists_hashed`: there are outside functions for
    which this holds.

  Limit: each script has at most 10,000 bytes. All other sizes in `LoadedInput`
  and `SpentLimits` follow from the weight limit of a block, see
  `Core/LoadedBlock`.
-/

namespace BtcLean.Impl.ISA.RV64.CoreScriptHash.Loaded

open BtcLean.Impl.ISA.Core.CacheLoader (seat)
open BtcLean.Impl.ISA.Core.SecpParse (Faithful pointBytes pairBytes faithful_example)
open BtcLean.Impl.ISA.Core.TaprootLoader (SpentLimits)
open BtcLean.Impl.ISA.Core.WitnessLoader (LoadedInput)
open BtcLean.Script (SignatureCache)
open BtcLean.Secp256k1 (Point)
open CoreSpend (Data)
open Wide

variable {flags : Script.Flags} {coins : List Coin} {i : Nat} {tx : Tx} {input : TxIn}
  {coin : Coin} {encode : Point → Vector UInt8 64} {pair : Nat → Nat → Vector UInt8 64}
  {H : Heap (Data permissions)} {F : Flight H} {lib : Library} {seen : Option SignatureCache}

/-- The contract for the lookups of this checker. -/
theorem looksUp_iff :
    LooksUp lib seen ↔ lib.Covers (CacheGet.lookups permissions seat (seen.map (·.known))) := by
  cases seen with
  | none => exact ⟨fun _ _ ready => ready.elim, fun _ _ none => absurd none (by simp)⟩
  | some cache =>
    refine ⟨fun h => h cache rfl, fun h other same => ?_⟩
    cases same
    exact h

/-- Every spend with the linked hash functions, with any allocator that does not
hand out the caller's memory. -/
theorem served_hashed_cached
    (h : Assumed permissions H F lib encode pair seat (seen.map (·.known)))
    (faithful : Faithful encode pair)
    (held : Reserved H (cachedCaller seen flags coins i tx input coin).mem)
    (room : H.room (cachedCaller seen flags coins i tx input coin).mem
      (0 + everyRequests flags input.scriptSig.code.val coin.output.scriptPubKey.code.val
        (tx.inputWitness i)))
    (spent : LoadedInput coins i tx input coin) (outputs : SpentLimits (coins.map Coin.output))
    (needs : flags.witness = true → flags.p2sh = true) :
    Leads permissions lib (cachedCaller seen flags coins i tx input coin)
      (JudgedBy seen flags coins i tx input coin) :=
  h.hashed (hash_program spent.small) fun _ raise functions keys lookup =>
    served_every_cached raise functions keys faithful (looksUp_iff.mpr lookup) held room spent
      outputs needs

/-- The same for a checker without a signature cache. -/
theorem served_hashed (h : Assumed permissions H F lib encode pair seat none)
    (faithful : Faithful encode pair)
    (held : Reserved H (tapCaller flags coins i tx input coin).mem)
    (room : H.room (tapCaller flags coins i tx input coin).mem
      (0 + everyRequests flags input.scriptSig.code.val coin.output.scriptPubKey.code.val
        (tx.inputWitness i)))
    (spent : LoadedInput coins i tx input coin) (outputs : SpentLimits (coins.map Coin.output))
    (needs : flags.witness = true → flags.p2sh = true) :
    Leads permissions lib (tapCaller flags coins i tx input coin)
      (Judged flags coins i tx input coin) :=
  (served_hashed_cached (seen := none) h faithful held room spent outputs needs).mono
    fun _ => .of_none

/-- For every spend and every signature cache there are outside functions that
meet the remaining contracts, and with them the call returns the judgment. -/
theorem exists_hashed_cached (seen : Option SignatureCache)
    (spent : LoadedInput coins i tx input coin) (outputs : SpentLimits (coins.map Coin.output))
    (needs : flags.witness = true → flags.p2sh = true) :
    ∃ (H : Heap (Data permissions)) (F : Flight H) (lib : Library),
      Assumed permissions H F lib pointBytes pairBytes seat (seen.map (·.known)) ∧
      Leads permissions lib (cachedCaller seen flags coins i tx input coin)
        (JudgedBy seen flags coins i tx input coin) := by
  obtain ⟨H, F, lib, raise, functions, cover, lookup, held, room⟩ :=
    outsideTaproot (cachedCaller seen flags coins i tx input coin).mem pointBytes pairBytes seen
  have all := Assumed.extend raise functions cover (looksUp_iff.mp lookup)
    fun _ mem => absurd mem List.not_mem_nil
  exact ⟨H, F, _, all, served_hashed_cached all faithful_example held
    (room _ (everyRequests_le spent)) spent outputs needs⟩

/-- The same for a checker without a signature cache. -/
theorem exists_hashed (spent : LoadedInput coins i tx input coin)
    (outputs : SpentLimits (coins.map Coin.output))
    (needs : flags.witness = true → flags.p2sh = true) :
    ∃ (H : Heap (Data permissions)) (F : Flight H) (lib : Library),
      Assumed permissions H F lib pointBytes pairBytes seat none ∧
      Leads permissions lib (tapCaller flags coins i tx input coin)
        (Judged flags coins i tx input coin) := by
  obtain ⟨H, F, lib, all, served⟩ :=
    exists_hashed_cached (flags := flags) none spent outputs needs
  exact ⟨H, F, lib, all, served.mono fun _ => .of_none⟩

end BtcLean.Impl.ISA.RV64.CoreScriptHash.Loaded
