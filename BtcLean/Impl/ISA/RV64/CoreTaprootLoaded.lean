import BtcLean.Impl.ISA.Core.TaprootInput
import BtcLean.Impl.ISA.RV64.CoreTaprootAgree
import BtcLean.Impl.ISA.RV64.CoreTaprootLoadedCall
import BtcLean.Impl.ISA.RV64.CoreTaprootOutside
import BtcLean.Impl.ISA.RV64.CoreWitnessLoaded

/-!
  # P2TR on RV64 in one concrete memory

  The caller is the fixed program image with the transaction, all spent
  outputs, the prepared hashes, both scripts, the whole witness, the exception
  tables and the registers of the call. No condition on the machine state remains.

  Checked claims:
  * `served_taproot_every`: for every P2TR spend the call returns the judgment
    of `scriptCheck` and stores the code of the reference error.
  * `served_taproot`: the same without the assumption about the C++ exception
    runtime for spends whose tapscript makes no number too long.
  * `exists_taproot`: for every such spend there are outside functions for
    which this holds. So the conditions of the Taproot theorems can be met
    together.
-/

namespace BtcLean.Impl.ISA.RV64.CoreScriptHash.Loaded

open BtcLean.Impl.Btcd.RiscV (Memory State)
open BtcLean.Impl.ISA.Core (LoadedCache longest longest_le witnessUnits)
open BtcLean.Impl.ISA.Core.SecpParse (Faithful pointBytes pairBytes faithful_example)
open BtcLean.Impl.ISA.Core.CacheLoader (seat)
open BtcLean.Impl.ISA.Core.TaprootLoader (SpentLimits)
open BtcLean.Impl.ISA.Core.WitnessLoader (LoadedInput TaprootInput cacheAt rowsOf rowsOf_bytes)
open BtcLean.Impl.ISA.SlotHeap (slotHeap)
open BtcLean.Script (SignatureCache inputCheck)
open BtcLean.Impl.ISA.Spend (TapNumbers longPushes)
open BtcLean.Secp256k1 (Point)
open CoreEval (tapscriptNeed)
open CoreSpend (Data Throws throwLibrary)
open CoreTaproot (leafRuns_every)

variable {flags : Script.Flags} {coins : List Coin} {i n : Nat} {tx : Tx} {input : TxIn}
  {coin : Coin} {program : List UInt8} {encode : Point → Vector UInt8 64}
  {pair : Nat → Nat → Vector UInt8 64} {H : Heap (Data permissions)}
  {F : Flight H} {lib : Library} {seen : Option LoadedCache}
  {known : Option SignatureCache}

/-- The caller is about to check input `i` of the transaction. Its memory has
the spent outputs of all inputs and, if `seen` is a signature cache, a checker
with this cache. -/
def loadedCaller (seen : Option LoadedCache) (flags : Script.Flags) (coins : List Coin) (i : Nat)
    (tx : Tx) (input : TxIn) (coin : Coin) : State :=
  witnessStart flags (revealed seen (inputCheck none coins i tx) coin (tx.inputWitness i))
    input.scriptSig.code.val coin.output.scriptPubKey.code.val (tx.inputWitness i)

/-- The same with a checker that only reads its cache. -/
abbrev cachedCaller (known : Option SignatureCache) : Script.Flags → List Coin → Nat → Tx →
    TxIn → Coin → State := loadedCaller (known.map (LoadedCache.mk · false))

/-- The same with a checker without a cache. -/
abbrev tapCaller : Script.Flags → List Coin → Nat → Tx → TxIn → Coin → State := loadedCaller none

/-- The storage requests of a P2TR spend with an unlocking script of `n`
tokens and the given witness. -/
def tapRequests (n : Nat) (witness : List (List UInt8)) : Nat :=
  scriptRequests (tapscriptNeed 402 (longest witness) + witnessUnits witness + 1) (24 * 2) n
    (24 * n)

/-- The checker and the flags, for a checker with the signature cache `seen`
and a judgment that uses the entries of `known`. -/
theorem tapMain (spent : LoadedInput coins i tx input coin)
    (outputs : SpentLimits (coins.map Coin.output)) (sha : lib.Covers (CoreSha.library permissions))
    (answers : Answers H lib seen known)
    (held : Reserved H (loadedCaller seen flags coins i tx input coin).mem) :
    VerifySpend permissions H lib stack (loadedCaller seen flags coins i tx input coin).mem
      (witnessCall flags input.scriptSig.code.val coin.output.scriptPubKey.code.val
        (tx.inputWitness i)) (methodsOf seen) Core.Legacy.transaction cacheAt
      (inputCheck known coins i tx) flags :=
  suppliedMain methodsPlace (methodsAt spent.small).1 (timelocksAt spent.small held)
    (revealedMain (ctx := inputCheck known coins i tx) spent.small spent.limits spent.valid
      spent.amount spent.paid outputs spent.witness sha answers held .base) held

/-- P2TR. If a tapscript makes a number too long, the library needs the C++
exception runtime. -/
private theorem served (functions : Outside permissions H lib encode pair)
    (cover : lib.Covers (XOnly.library permissions encode)) (faithful : Faithful encode pair)
    (held : Reserved H (tapCaller flags coins i tx input coin).mem)
    (room : H.room (tapCaller flags coins i tx input coin).mem
      (0 + tapRequests n (tx.inputWitness i)))
    (spent : TaprootInput coins i tx input coin program n) (few : n ≤ 1000)
    (p2sh : flags.p2sh = true) (on : flags.witness = true)
    (throws : ¬TapNumbers flags (inputCheck none coins i tx) (tx.inputWitness i) program →
      Throws permissions H lib stack (tapCaller flags coins i tx input coin).mem) :
    Served permissions lib (Judged flags coins i tx input coin)
      (tapCaller flags coins i tx input coin) := by
  have h := revealedPrepared (seen := none) (ctx := inputCheck none coins i tx) (coin := coin)
    (empty := (tx.inputWitness i).isEmpty) (sig := input.scriptSig.code.val) spent.small
    spent.outputs spent.witness spent.index
  have out : (coins.map Coin.output)[i]? = some coin.output := by
    rw [List.getElem?_map, spent.spent]
    rfl
  have around := services (empty := (tx.inputWitness i).isEmpty)
    (sig := input.scriptSig.code.val) functions faithful held spent.small
  have main := tapMain spent.toLoadedInput spent.outputs functions.sha .generic held
  have objects := tapSpending (lib := lib) (ctx := inputCheck none coins i tx) spent.small
    spent.limits spent.outputs spent.witness (by simpa using spent.ordered) spent.selected out
    functions.sha .generic held
  have leaf := leafRuns_every (cell := (witnessCall flags input.scriptSig.code.val
    coin.output.scriptPubKey.code.val (tx.inputWitness i)).cell) around cover objects main.timelock
    (by rwa [rowsOf_bytes])
  rw [rowsOf_bytes] at leaf
  exact agree_taproot around functions.order cover
    (suppliedFixed functions spent.toLoadedInput h held) (witnessCode spent.small) main objects rfl
    (committing spent.small held) (tapCode spent.small held)
    (suppliedInput held h spent.witness) rowsOf_bytes p2sh on
    ⟨spent.ordered, spent.selected, spent.spent, rfl, rfl, rfl⟩
    (suppliedEntry held room) spent.simple few spent.lock spent.size
    leaf
    fun _ done => .done (.of_none ⟨done.site.pc, done.site.top, done.value, done.status⟩)

/-- P2TR, with any allocator that does not hand out the caller's memory. No
assumption about exceptions is necessary if no number is too long. -/
theorem served_taproot (functions : Outside permissions H lib encode pair)
    (cover : lib.Covers (XOnly.library permissions encode)) (faithful : Faithful encode pair)
    (held : Reserved H (tapCaller flags coins i tx input coin).mem)
    (room : H.room (tapCaller flags coins i tx input coin).mem
      (0 + tapRequests n (tx.inputWitness i)))
    (spent : TaprootInput coins i tx input coin program n) (few : n ≤ 1000)
    (p2sh : flags.p2sh = true) (on : flags.witness = true)
    (numbers : TapNumbers flags (inputCheck none coins i tx) (tx.inputWitness i) program) :
    Served permissions lib (Judged flags coins i tx input coin)
      (tapCaller flags coins i tx input coin) :=
  served functions cover faithful held room spent few p2sh on fun bad => absurd numbers bad

/-- P2TR with the C++ exception runtime. The witness is any one that fits in
the caller's memory. -/
theorem served_taproot_every (raise : lib.Covers (throwLibrary H F))
    (functions : Outside permissions H lib encode pair)
    (cover : lib.Covers (XOnly.library permissions encode)) (faithful : Faithful encode pair)
    (held : Reserved H (tapCaller flags coins i tx input coin).mem)
    (room : H.room (tapCaller flags coins i tx input coin).mem
      (0 + tapRequests n (tx.inputWitness i)))
    (spent : TaprootInput coins i tx input coin program n) (few : n ≤ 1000)
    (p2sh : flags.p2sh = true) (on : flags.witness = true) :
    Served permissions lib (Judged flags coins i tx input coin)
      (tapCaller flags coins i tx input coin) :=
  served functions cover faithful held room spent few p2sh on fun _ =>
    ⟨F, throwing raise spent.small held⟩

/-- Outside functions for every spend, with an allocator that grants up to
1,700,000,000 requests. They answer the lookups in the signature cache `known`. -/
theorem outsideTaproot (m : Memory) (encode : Point → Vector UInt8 64)
    (pair : Nat → Nat → Vector UInt8 64) (known : Option SignatureCache) :
    ∃ (H : Heap (Data permissions)) (F : Flight H) (lib : Library),
      lib.Covers (throwLibrary H F) ∧ Outside permissions H lib encode pair ∧
      lib.Covers (XOnly.library permissions encode) ∧ LooksUp lib known ∧ Reserved H m ∧
      ∀ k ≤ 1700000000, H.room m k := by
  obtain ⟨F, lib, raise, functions, cover, lookup⟩ := outside_taproot_every m arenaData (by decide)
    (by decide) (by decide) encode pair seat ((known.map SignatureCache.known).getD fun _ => false)
  refine ⟨_, F, lib, raise, functions, cover, fun cache some => ?_, arenaReserved m,
    fun k few => ?_⟩
  · subst some
    exact lookup
  · exact SlotHeap.room_blank (few.trans (by decide))

/-- For every P2TR spend there are outside functions that meet their
contracts, and with them the call returns the judgment. -/
theorem exists_taproot (spent : TaprootInput coins i tx input coin program n) (few : n ≤ 1000)
    (p2sh : flags.p2sh = true) (on : flags.witness = true) :
    ∃ (H : Heap (Data permissions)) (F : Flight H) (lib : Library),
      lib.Covers (throwLibrary H F) ∧ Outside permissions H lib pointBytes pairBytes ∧
      lib.Covers (XOnly.library permissions pointBytes) ∧
      Served permissions lib (Judged flags coins i tx input coin)
        (tapCaller flags coins i tx input coin) := by
  obtain ⟨H, F, lib, raise, functions, cover, -, held, room⟩ :=
    outsideTaproot (tapCaller flags coins i tx input coin).mem pointBytes pairBytes none
  have count := spent.witness.count
  have most := longest_le spent.witness.each
  have copies := spent.witness.units
  exact ⟨H, F, lib, raise, functions, cover, served_taproot_every raise functions cover
    faithful_example held (room _ (by
      unfold tapRequests scriptRequests tapscriptNeed longPushes; omega))
    spent few p2sh on⟩

end BtcLean.Impl.ISA.RV64.CoreScriptHash.Loaded
