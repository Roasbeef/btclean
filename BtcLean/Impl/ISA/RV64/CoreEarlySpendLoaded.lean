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
  * `served_beforeTaproot_every`: with a C++ exception runtime among the
    outside functions this also holds if a number is too long.
  * `exists_beforeTaproot`: such outside functions and an allocator with
    enough room exist.
-/

namespace BtcLean.Impl.ISA.RV64.CoreScriptHash.Loaded

open BtcLean.Impl.ISA.Core (le_longest longest)
open BtcLean.Impl.ISA.Core.SecpParse (Faithful faithful_example pairBytes pointBytes)
open BtcLean.Impl.ISA.Core.WitnessLoader (LoadedInput)
open BtcLean.Impl.ISA.Spend (EarlySpend TaprootLock)
open BtcLean.Secp256k1 (Point)
open CoreSpend (Data throwLibrary)

variable {flags : Script.Flags} {coins : List Coin} {i : Nat} {tx : Tx} {input : TxIn}
  {coin : Coin} {encode : Point → Vector UInt8 64} {pair : Nat → Nat → Vector UInt8 64}
  {H : Heap (Data permissions)} {F : Flight H} {lib : Library}

/-- Any spend before Taproot, with any allocator that does not hand out the
caller's memory. -/
theorem served_beforeTaproot (functions : Outside permissions H lib encode pair)
    (faithful : Faithful encode pair)
    (held : Reserved H (witnessCaller flags i tx input coin).mem)
    (room : H.room (witnessCaller flags i tx input coin).mem
      (0 + earlyRequests input.scriptSig.code.val coin.output.scriptPubKey.code.val
        (tx.inputWitness i)))
    (spent : LoadedInput coins i tx input coin)
    (covered : EarlySpend none flags coins i tx input coin) :
    Served permissions lib (Judged flags coins i tx input coin)
      (witnessCaller flags i tx input coin) :=
  agree_beforeTaproot (services functions faithful held spent.small)
    (witnessFixed functions spent held) (witnessCode spent.small) (witnessMain spent held)
    (witnessSpend spent held) ⟨spent.ordered, spent.selected, spent.spent, rfl, rfl, rfl⟩
    (witnessEntry held room) covered
    fun _ done => .done (.of_none ⟨done.site.pc, done.site.top, done.value, done.status⟩)

/-- The same if a number may be too long. The outside functions then include a
C++ exception runtime. -/
theorem served_beforeTaproot_every (functions : Outside permissions H lib encode pair)
    (raise : lib.Covers (throwLibrary H F)) (faithful : Faithful encode pair)
    (held : Reserved H (witnessCaller flags i tx input coin).mem)
    (room : H.room (witnessCaller flags i tx input coin).mem
      (0 + earlyRequests input.scriptSig.code.val coin.output.scriptPubKey.code.val
        (tx.inputWitness i)))
    (spent : LoadedInput coins i tx input coin) (needs : flags.witness = true → flags.p2sh = true)
    (early : flags.witness = true → ¬TaprootLock flags coin.output.scriptPubKey.code.val) :
    Served permissions lib (Judged flags coins i tx input coin)
      (witnessCaller flags i tx input coin) :=
  agree_beforeTaproot_every ⟨F, throwing raise spent.small held⟩
    (services functions faithful held spent.small)
    (witnessFixed functions spent held) (witnessCode spent.small) (witnessMain spent held)
    (witnessSpend spent held) needs
    ⟨spent.ordered, spent.selected, spent.spent, rfl, rfl, rfl⟩ (witnessEntry held room) early
    fun _ done => .done (.of_none ⟨done.site.pc, done.site.top, done.value, done.status⟩)

/-- For every spend before Taproot there are outside functions that meet their
contracts, and with them the call returns the judgment. -/
theorem exists_beforeTaproot (spent : LoadedInput coins i tx input coin)
    (needs : flags.witness = true → flags.p2sh = true)
    (early : flags.witness = true → ¬TaprootLock flags coin.output.scriptPubKey.code.val) :
    ∃ (H : Heap (Data permissions)) (F : Flight H) (lib : Library),
      lib.Covers (throwLibrary H F) ∧ Outside permissions H lib pointBytes pairBytes ∧
      Served permissions lib (Judged flags coins i tx input coin)
        (witnessCaller flags i tx input coin) := by
  let start := (witnessCaller flags i tx input coin).mem
  obtain ⟨F, lib, raise, functions⟩ := outside_throwing start arenaData (by decide) (by decide)
    (by decide) pointBytes pairBytes
  refine ⟨_, F, lib, raise, functions, served_beforeTaproot_every functions raise
    faithful_example (arenaReserved _) ?_ spent needs early⟩
  refine SlotHeap.room_blank (le_trans ?_ (by decide : 1700000000 ≤ SlotHeap.slots 0x6E0000000000))
  have := spent.small
  have := spent.short
  have := spent.witness.count
  have := spent.witness.units
  have joint := spent.joint
  have : CoreWitness.scriptLength (tx.inputWitness i) ≤ longest (tx.inputWitness i) := by
    unfold CoreWitness.scriptLength
    cases last : (tx.inputWitness i).getLast? with
    | none => exact Nat.zero_le _
    | some item => exact le_longest (List.mem_of_getLast? last)
  unfold earlyRequests legacyRequests programRequests scriptRequests CoreWitness.requests
    Core.wide Core.share
  omega

end BtcLean.Impl.ISA.RV64.CoreScriptHash.Loaded
