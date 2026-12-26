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
  * `exists_every`: there are outside functions for which this holds. So the
    conditions of `agree_every` can be met together, for every spend that fits
    in the memory.

  Limits: the witness of a spend before Taproot has at most 1101 items. The
  memory has room for the sizes in `LoadedInput` and `SpentLimits`.
-/

namespace BtcLean.Impl.ISA.RV64.CoreScriptHash.Loaded

open BtcLean.Impl.ISA.Core.SecpParse (Faithful pointBytes pairBytes faithful_example)
open BtcLean.Impl.ISA.Core.TaprootLoader (SpentLimits)
open BtcLean.Impl.ISA.Core.WitnessLoader (LoadedInput rowsOf_bytes)
open BtcLean.Impl.ISA.Spend (TaprootLock inputSpend)
open BtcLean.Secp256k1 (Point)
open CoreEval (tapscriptNeed)
open CoreSpend (Data throwLibrary)
open CoreWitness (scriptLength)

variable {flags : Script.Flags} {coins : List Coin} {i : Nat} {tx : Tx} {input : TxIn}
  {coin : Coin} {encode : Point → Vector UInt8 64} {pair : Nat → Nat → Vector UInt8 64}
  {H : Heap (Data permissions)} {F : Flight H} {lib : Library}

/-- Every spend, with any allocator that does not hand out the caller's
memory. -/
theorem served_every (raise : lib.Covers (throwLibrary H F))
    (functions : Outside permissions H lib encode pair)
    (cover : lib.Covers (XOnly.library permissions encode)) (faithful : Faithful encode pair)
    (held : Reserved H (tapCaller flags coins i tx input coin).mem)
    (room : H.room (tapCaller flags coins i tx input coin).mem
      (0 + everyRequests input.scriptSig.code.val coin.output.scriptPubKey.code.val
        (tx.inputWitness i)))
    (spent : LoadedInput coins i tx input coin) (outputs : SpentLimits (coins.map Coin.output))
    (needs : flags.witness = true → flags.p2sh = true)
    (few : ¬(flags.witness = true ∧ TaprootLock flags coin.output.scriptPubKey.code.val) →
      (tx.inputWitness i).length ≤ 1101) :
    Served permissions lib (Judged flags coins i tx input coin)
      (tapCaller flags coins i tx input coin) := by
  have h := revealedPrepared (ctx := inputSpend coins i tx) (coin := coin)
    (empty := (tx.inputWitness i).isEmpty) (sig := input.scriptSig.code.val) spent.small
    outputs spent.witness spent.index
  have keep := revealedKeeps (ctx := inputSpend coins i tx) (coin := coin)
    (empty := (tx.inputWitness i).isEmpty) (sig := input.scriptSig.code.val) spent.small
    outputs spent.witness
  have out : (coins.map Coin.output)[i]? = some coin.output := by
    rw [List.getElem?_map, spent.spent]
    rfl
  exact agree_every ⟨F, throwing raise spent.small held⟩
    (services functions faithful held spent.small) (suppliedFixed functions spent h held)
    (witnessCode spent.small)
    (suppliedMain spent.small (suppliedSpending (ctx := inputSpend coins i tx) spent.small
      spent.limits spent.valid spent.amount spent.paid h keep held) held)
    { spend := suppliedSpending (ctx := inputSpend coins i tx) spent.small spent.limits
        spent.valid spent.amount spent.paid h keep held
      input := suppliedInput held h spent.witness
      items := rowsOf_bytes } needs
    ⟨spent.ordered, spent.selected, spent.spent, rfl, rfl, rfl⟩ (suppliedEntry held room) few
    (fun _ _ _ _ => ⟨tapPlaces (inputSpend coins i tx), input, coin.output,
      { order := functions.order
        cover := cover
        same := rfl
        spend := tapSpending (ctx := inputSpend coins i tx) spent.small spent.limits outputs
          spent.witness (by simpa using spent.ordered) spent.selected out held
        tools := committing spent.small held
        linked := tapCode spent.small held }⟩)
    fun _ done => .done ⟨done.site.pc, done.site.top, done.value, done.status⟩

/-- For every spend there are outside functions that meet their contracts, and
with them the call returns the judgment. -/
theorem exists_every (spent : LoadedInput coins i tx input coin)
    (outputs : SpentLimits (coins.map Coin.output))
    (needs : flags.witness = true → flags.p2sh = true)
    (few : ¬(flags.witness = true ∧ TaprootLock flags coin.output.scriptPubKey.code.val) →
      (tx.inputWitness i).length ≤ 1101) :
    ∃ (H : Heap (Data permissions)) (F : Flight H) (lib : Library),
      lib.Covers (throwLibrary H F) ∧ Outside permissions H lib pointBytes pairBytes ∧
      lib.Covers (XOnly.library permissions pointBytes) ∧
      Served permissions lib (Judged flags coins i tx input coin)
        (tapCaller flags coins i tx input coin) := by
  obtain ⟨H, F, lib, raise, functions, cover, held, room⟩ :=
    outsideTaproot (tapCaller flags coins i tx input coin).mem pointBytes pairBytes
  refine ⟨H, F, lib, raise, functions, cover, served_every raise functions cover faithful_example
    held (room _ ?_) spent outputs needs few⟩
  have count := spent.witness.count
  have small := spent.small
  have short := spent.short
  have last : scriptLength (tx.inputWitness i) ≤ 32736 := by
    unfold scriptLength
    cases found : (tx.inputWitness i).getLast? with
    | none => exact Nat.zero_le _
    | some item => exact spent.witness.each item (List.mem_of_getLast? found)
  unfold everyRequests earlyRequests legacyRequests programRequests taprootRequests scriptRequests
    tapscriptNeed CoreWitness.requests
  omega

end BtcLean.Impl.ISA.RV64.CoreScriptHash.Loaded
