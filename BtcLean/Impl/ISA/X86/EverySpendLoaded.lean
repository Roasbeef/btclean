import BtcLean.Impl.ISA.X86.EverySpendVerify
import BtcLean.Impl.ISA.X86.TapSpendLoaded
import BtcLean.Impl.ISA.X86.ThrowLoaded

/-!
  # Every spend on x86-64 in one concrete memory

  The caller is the one of `TapSpendLoaded`: the fixed program image with the
  transaction, all spent outputs, the prepared hashes, both scripts, the whole
  witness, the code of the Taproot rules and the exception tables. The scripts
  may use every opcode. No condition on the machine state remains.

  The storage functions use the arena of the permissions, `2 ^ 42` bytes from
  `2 ^ 41`. Each slot of 64 KiB has as much table space, so the allocator grants
  `2 ^ 25` requests.

  Checked claims:
  * `served_every`: for every spend in this memory the call returns the
    judgment of `scriptCheck` and stores the code of the reference error.
  * `served_every_cached`: the same for a checker with a signature cache. The
    judgment is then the one for the entries that the cache holds.
  * `outsideEvery`: there are outside functions with the exception runtime and
    the x-only library, and an allocator that grants `2 ^ 25` requests and does
    not hand out the caller's memory.
  * `exists_every`, `exists_every_cached`: so the conditions of `agree_every`
    can be met together, for every spend that fits in the memory and for every
    cache.

  Limit: the memory has room for the sizes in `LoadedInput` and `SpentLimits`.
-/

namespace BtcLean.Impl.ISA.X86.ScriptHash.Loaded

open BtcLean.Impl.Btcd.RiscV (Memory)
open BtcLean.Impl.ISA.Core (longest_le)
open BtcLean.Impl.ISA.Core.CacheLoader (seat)
open BtcLean.Impl.ISA.Core.SecpParse (Faithful pointBytes pairBytes faithful_example)
open BtcLean.Impl.ISA.Core.TaprootLoader (SpentLimits)
open BtcLean.Impl.ISA.Core.WitnessLoader (LoadedInput)
open BtcLean.Script (SignatureCache inputCheck)
open BtcLean.Impl.ISA.Spend (longPushes)
open BtcLean.Secp256k1 (Point)
open Verify.SequencePool (permissions)

variable {flags : Script.Flags} {f : Flags} {coins : List Coin} {i : Nat} {tx : Tx}
  {input : TxIn} {coin : Coin} {encode : Point → Vector UInt8 64}
  {pair : Nat → Nat → Vector UInt8 64} {H : Heap (Data permissions)} {F : Flight H}
  {lib : Library} {seen : Option SignatureCache}

/-- Outside functions with the exception runtime and the x-only library, and an
allocator that grants up to `2 ^ 25` requests. They answer the lookups in the
signature cache `seen`. -/
theorem outsideEvery (m : Memory) (encode : Point → Vector UInt8 64)
    (pair : Nat → Nat → Vector UInt8 64) (seen : Option SignatureCache) :
    ∃ (H : Heap (Data permissions)) (F : Flight H) (lib : Library),
      lib.Covers (throwLibrary H F) ∧ Outside permissions H lib encode pair ∧
      lib.Covers (XOnly.library permissions encode) ∧ LooksUp lib seen ∧ Reserved H m ∧
      ∀ k ≤ 2 ^ 25, H.room m k := by
  obtain ⟨F, lib, raise, functions, cover, lookup⟩ := outside_taproot_every m arenaData (by decide)
    (by decide) (by decide) encode pair seat ((seen.map SignatureCache.known).getD fun _ => false)
  refine ⟨_, F, lib, raise, functions, cover, fun cache some => ?_, arenaReserved m,
    fun k few => SlotHeap.room_blank (few.trans (by decide))⟩
  subst some
  exact lookup

/-- Every spend, with any allocator that does not hand out the caller's
memory. The checker has the signature cache `seen`, or no cache at all. -/
theorem served_every_cached (raise : lib.Covers (throwLibrary H F))
    (functions : Outside permissions H lib encode pair)
    (cover : lib.Covers (XOnly.library permissions encode)) (faithful : Faithful encode pair)
    (lookup : LooksUp lib seen)
    (held : Reserved H (cachedCaller seen flags f coins i tx input coin).mem)
    (room : H.room (cachedCaller seen flags f coins i tx input coin).mem
      (0 + everyRequests flags input.scriptSig.code.val coin.output.scriptPubKey.code.val
        (tx.inputWitness i)))
    (spent : LoadedInput coins i tx input coin) (outputs : SpentLimits (coins.map Coin.output))
    (needs : flags.witness = true → flags.p2sh = true) :
    Served permissions lib (JudgedBy seen flags coins i tx input coin)
      (cachedCaller seen flags f coins i tx input coin) := by
  have out : (coins.map Coin.output)[i]? = some coin.output := by
    rw [List.getElem?_map, spent.spent]
    rfl
  exact agree_every ⟨F, throwing raise spent.small held⟩
    (services functions faithful held spent.small) (tapFixed functions spent outputs held)
    (revealedCode spent.small outputs spent.witness)
    (tapMain spent outputs functions.sha lookup held)
    (tapWitness spent outputs functions.sha lookup held) needs
    ⟨spent.ordered, spent.selected, spent.spent, rfl, rfl, rfl⟩ (tapEntry spent held room)
    (fun _ _ _ _ _ => ⟨tapPlaces (inputCheck seen coins i tx), input, coin.output,
      { cover := cover
        same := rfl
        spend := tapSpending (ctx := inputCheck seen coins i tx) spent.small spent.limits outputs
          spent.witness (by simpa using spent.ordered) spent.selected out functions.sha lookup held
        tools := committing spent.small held
        linked := tapLinked spent.small }⟩)
    fun _ done => .done ⟨done.site.pc, done.site.top, done.value.trans (by split_ifs <;> rfl),
      done.status⟩

/-- Every spend with a checker that has no signature cache. -/
theorem served_every (raise : lib.Covers (throwLibrary H F))
    (functions : Outside permissions H lib encode pair)
    (cover : lib.Covers (XOnly.library permissions encode)) (faithful : Faithful encode pair)
    (held : Reserved H (tapCaller flags f coins i tx input coin).mem)
    (room : H.room (tapCaller flags f coins i tx input coin).mem
      (0 + everyRequests flags input.scriptSig.code.val coin.output.scriptPubKey.code.val
        (tx.inputWitness i)))
    (spent : LoadedInput coins i tx input coin) (outputs : SpentLimits (coins.map Coin.output))
    (needs : flags.witness = true → flags.p2sh = true) :
    Served permissions lib (Judged flags coins i tx input coin)
      (tapCaller flags f coins i tx input coin) :=
  (served_every_cached raise functions cover faithful looksUp_none held room spent outputs
    needs).mono fun _ => .of_none

/-- For every spend and every signature cache there are outside functions that
meet their contracts, and with them the call returns the judgment. -/
theorem exists_every_cached (seen : Option SignatureCache)
    (spent : LoadedInput coins i tx input coin) (outputs : SpentLimits (coins.map Coin.output))
    (needs : flags.witness = true → flags.p2sh = true) :
    ∃ (H : Heap (Data permissions)) (F : Flight H) (lib : Library),
      lib.Covers (throwLibrary H F) ∧ Outside permissions H lib pointBytes pairBytes ∧
      lib.Covers (XOnly.library permissions pointBytes) ∧ LooksUp lib seen ∧
      Served permissions lib (JudgedBy seen flags coins i tx input coin)
        (cachedCaller seen flags f coins i tx input coin) := by
  obtain ⟨H, F, lib, raise, functions, cover, lookup, held, room⟩ :=
    outsideEvery (cachedCaller seen flags f coins i tx input coin).mem pointBytes pairBytes seen
  refine ⟨H, F, lib, raise, functions, cover, lookup, served_every_cached raise functions cover
    faithful_example lookup held (room _ ?_) spent outputs needs⟩
  have count := spent.witness.count
  have most := longest_le spent.witness.each
  have copies := spent.witness.units
  have small := spent.small
  have short := spent.short
  have last : Witness.scriptLength (tx.inputWitness i) ≤ 32736 := by
    unfold Witness.scriptLength
    cases found : (tx.inputWitness i).getLast? with
    | none => exact Nat.zero_le _
    | some item => exact spent.witness.each item (List.mem_of_getLast? found)
  unfold everyRequests
  split_ifs
  · unfold taprootRequests runRequests CoreTaproot.requests Interpreter.tapscriptNeed longPushes
    rw [show max 402 5 = 402 from rfl]
    omega
  · unfold earlyRequests legacyRequests programRequests runRequests Witness.requests
      Core.wide Core.share
    omega

/-- The same for a checker without a signature cache. -/
theorem exists_every (spent : LoadedInput coins i tx input coin)
    (outputs : SpentLimits (coins.map Coin.output))
    (needs : flags.witness = true → flags.p2sh = true) :
    ∃ (H : Heap (Data permissions)) (F : Flight H) (lib : Library),
      lib.Covers (throwLibrary H F) ∧ Outside permissions H lib pointBytes pairBytes ∧
      lib.Covers (XOnly.library permissions pointBytes) ∧
      Served permissions lib (Judged flags coins i tx input coin)
        (tapCaller flags f coins i tx input coin) := by
  obtain ⟨H, F, lib, raise, functions, cover, -, served⟩ :=
    exists_every_cached (flags := flags) (f := f) none spent outputs needs
  exact ⟨H, F, lib, raise, functions, cover, served.mono fun _ => .of_none⟩

end BtcLean.Impl.ISA.X86.ScriptHash.Loaded
