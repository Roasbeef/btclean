import BtcLean.Impl.ISA.RV64.CoreEverySpendVerify
import BtcLean.Impl.ISA.RV64.CoreTaprootLoaded

/-!
  # Every spend on RV64 in one concrete memory

  The caller is the one of `CoreTaprootLoaded`: the fixed program image with the
  transaction, all spent outputs, the prepared hashes, both scripts, the whole
  witness and the exception tables. The scripts may use every opcode. No
  condition on the machine state remains.

  Checked claims:
  * `served_every`: for every spend in this memory the call returns the
    judgment of `scriptCheck` and stores the code of the reference error.
  * `served_every_cached`: the same for a checker with a signature cache. The
    judgment is then the one for the entries that the cache holds.
  * `exists_every`, `exists_every_cached`: there are outside functions for
    which this holds. So the conditions of `agree_every` can be met together,
    for every spend that fits in the memory and for every cache.

  Limit: the memory has room for the sizes in `LoadedInput` and `SpentLimits`.
-/

namespace BtcLean.Impl.ISA.RV64.CoreScriptHash.Loaded

open BtcLean.Impl.ISA.Core (longest_le)
open BtcLean.Impl.ISA.Core.SecpParse (Faithful pointBytes pairBytes faithful_example)
open BtcLean.Impl.ISA.Core.TaprootLoader (SpentLimits)
open BtcLean.Impl.ISA.Core.WitnessLoader (LoadedInput rowsOf_bytes)
open BtcLean.Script (SignatureCache inputCheck)
open BtcLean.Impl.ISA.Spend (longPushes)
open BtcLean.Secp256k1 (Point)
open CoreEval (tapscriptNeed)
open CoreSpend (Data throwLibrary)
open CoreWitness (scriptLength)

variable {flags : Script.Flags} {coins : List Coin} {i : Nat} {tx : Tx} {input : TxIn}
  {coin : Coin} {encode : Point → Vector UInt8 64} {pair : Nat → Nat → Vector UInt8 64}
  {H : Heap (Data permissions)} {F : Flight H} {lib : Library} {seen : Option SignatureCache}

/-- Every spend, with any allocator that does not hand out the caller's
memory. The checker has the signature cache `seen`, or no cache at all. -/
theorem served_every_cached (raise : lib.Covers (throwLibrary H F))
    (functions : Outside permissions H lib encode pair)
    (cover : lib.Covers (XOnly.library permissions encode)) (faithful : Faithful encode pair)
    (lookup : LooksUp lib seen)
    (held : Reserved H (cachedCaller seen flags coins i tx input coin).mem)
    (room : H.room (cachedCaller seen flags coins i tx input coin).mem
      (0 + everyRequests flags input.scriptSig.code.val coin.output.scriptPubKey.code.val
        (tx.inputWitness i)))
    (spent : LoadedInput coins i tx input coin) (outputs : SpentLimits (coins.map Coin.output))
    (needs : flags.witness = true → flags.p2sh = true) :
    Served permissions lib (JudgedBy seen flags coins i tx input coin)
      (cachedCaller seen flags coins i tx input coin) := by
  have h := revealedPrepared (ctx := inputCheck seen coins i tx) (coin := coin)
    (empty := (tx.inputWitness i).isEmpty) (sig := input.scriptSig.code.val) spent.small
    outputs spent.witness spent.index
  have out : (coins.map Coin.output)[i]? = some coin.output := by
    rw [List.getElem?_map, spent.spent]
    rfl
  exact agree_every ⟨F, throwing raise spent.small held⟩
    (services functions faithful held spent.small) (suppliedFixed functions spent h held)
    (witnessCode spent.small) (tapMain spent outputs functions.sha lookup held)
    { spend := fun _ _ => revealedMain (ctx := inputCheck seen coins i tx) spent.small
        spent.limits spent.valid spent.amount spent.paid outputs spent.witness functions.sha
        lookup held _
      input := suppliedInput held h spent.witness
      items := rowsOf_bytes } needs
    ⟨spent.ordered, spent.selected, spent.spent, rfl, rfl, rfl⟩ (suppliedEntry held room)
    (fun _ _ _ _ _ => ⟨tapPlaces (inputCheck seen coins i tx), input, coin.output,
      { order := functions.order
        cover := cover
        same := rfl
        spend := tapSpending (ctx := inputCheck seen coins i tx) spent.small spent.limits outputs
          spent.witness (by simpa using spent.ordered) spent.selected out functions.sha lookup held
        tools := committing spent.small held
        linked := tapCode spent.small held }⟩)
    fun _ done => .done ⟨done.site.pc, done.site.top, done.value, done.status⟩

/-- Every spend with a checker that has no signature cache. -/
theorem served_every (raise : lib.Covers (throwLibrary H F))
    (functions : Outside permissions H lib encode pair)
    (cover : lib.Covers (XOnly.library permissions encode)) (faithful : Faithful encode pair)
    (held : Reserved H (tapCaller flags coins i tx input coin).mem)
    (room : H.room (tapCaller flags coins i tx input coin).mem
      (0 + everyRequests flags input.scriptSig.code.val coin.output.scriptPubKey.code.val
        (tx.inputWitness i)))
    (spent : LoadedInput coins i tx input coin) (outputs : SpentLimits (coins.map Coin.output))
    (needs : flags.witness = true → flags.p2sh = true) :
    Served permissions lib (Judged flags coins i tx input coin)
      (tapCaller flags coins i tx input coin) :=
  (served_every_cached raise functions cover faithful looksUp_none held room spent outputs
    needs).mono fun _ => .of_none

/-- The allocator of the example has room for every spend in this memory. -/
theorem every_room (spent : LoadedInput coins i tx input coin) :
    0 + everyRequests flags input.scriptSig.code.val coin.output.scriptPubKey.code.val
      (tx.inputWitness i) ≤ 2 ^ 25 := by
  have count := spent.witness.count
  have most := longest_le spent.witness.each
  have copies := spent.witness.units
  have small := spent.small
  have short := spent.short
  have last : scriptLength (tx.inputWitness i) ≤ 32736 := by
    unfold scriptLength
    cases found : (tx.inputWitness i).getLast? with
    | none => exact Nat.zero_le _
    | some item => exact spent.witness.each item (List.mem_of_getLast? found)
  unfold everyRequests
  split_ifs
  · unfold taprootRequests scriptRequests tapscriptNeed longPushes
    omega
  · unfold earlyRequests legacyRequests programRequests scriptRequests CoreWitness.requests
      Core.wide Core.share
    omega

/-- For every spend and every signature cache there are outside functions that
meet their contracts, and with them the call returns the judgment. -/
theorem exists_every_cached (seen : Option SignatureCache)
    (spent : LoadedInput coins i tx input coin) (outputs : SpentLimits (coins.map Coin.output))
    (needs : flags.witness = true → flags.p2sh = true) :
    ∃ (H : Heap (Data permissions)) (F : Flight H) (lib : Library),
      lib.Covers (throwLibrary H F) ∧ Outside permissions H lib pointBytes pairBytes ∧
      lib.Covers (XOnly.library permissions pointBytes) ∧ LooksUp lib seen ∧
      Served permissions lib (JudgedBy seen flags coins i tx input coin)
        (cachedCaller seen flags coins i tx input coin) := by
  obtain ⟨H, F, lib, raise, functions, cover, lookup, held, room⟩ :=
    outsideTaproot (cachedCaller seen flags coins i tx input coin).mem pointBytes pairBytes seen
  exact ⟨H, F, lib, raise, functions, cover, lookup, served_every_cached raise functions cover
    faithful_example lookup held (room _ (every_room spent)) spent outputs needs⟩

/-- The same for a checker without a signature cache. -/
theorem exists_every (spent : LoadedInput coins i tx input coin)
    (outputs : SpentLimits (coins.map Coin.output))
    (needs : flags.witness = true → flags.p2sh = true) :
    ∃ (H : Heap (Data permissions)) (F : Flight H) (lib : Library),
      lib.Covers (throwLibrary H F) ∧ Outside permissions H lib pointBytes pairBytes ∧
      lib.Covers (XOnly.library permissions pointBytes) ∧
      Served permissions lib (Judged flags coins i tx input coin)
        (tapCaller flags coins i tx input coin) := by
  obtain ⟨H, F, lib, raise, functions, cover, -, served⟩ :=
    exists_every_cached (flags := flags) none spent outputs needs
  exact ⟨H, F, lib, raise, functions, cover, served.mono fun _ => .of_none⟩

end BtcLean.Impl.ISA.RV64.CoreScriptHash.Loaded
