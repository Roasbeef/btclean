import BtcLean.Impl.ISA.RV64.CacheHashedExample
import BtcLean.Impl.ISA.RV64.CoreEverySpendLinkedLoaded
import BtcLean.Impl.ISA.RV64.CoreHashLoaded
import BtcLean.Impl.ISA.RV64.CoreShortHash.Extend

/-!
  # Every spend with the linked signature cache and hash functions on RV64

  This is the memory of `CoreEverySpendLinkedLoaded`. Now the hash functions
  run from their linked code as well, both for VerifyScript and for the cache.

  Checked claims:
  * `served_linked_hashed`: for every spend in this memory the real run returns
    the judgment of `scriptCheck` and stores the code of the reference error.
    The table still holds only digests of valid signatures' inputs.
  * `exists_linked_hashed`: there are outside functions for which this holds,
    for every spend and for every honest table.

  One condition remains. It is about SHA-256, not about the code: an input that
  the real run asks the cache about has neither the zero digest nor the digest
  of another such input or of a logged one.

  Limits: the memory has room for the sizes in `LoadedInput` and `SpentLimits`.
  One hart runs. The functions of the C and C++ libraries, the locks and the
  secp256k1 library are contracts.
-/

namespace BtcLean.Impl.ISA.RV64.CoreScriptHash.Loaded

open BtcLean.Impl.Btcd.RiscV (Memory State)
open BtcLean.Impl.ISA.Core (LoadedCache)
open BtcLean.Impl.ISA.Core.CacheLoader (seat)
open BtcLean.Impl.ISA.Core.CacheTableLoader (table)
open BtcLean.Impl.ISA.Core.SecpParse (Faithful pointBytes pairBytes faithful_example)
open BtcLean.Impl.ISA.Core.TaprootLoader (SpentLimits)
open BtcLean.Impl.ISA.Core.WitnessLoader (LoadedInput)
open BtcLean.Impl.ISA.SlotHeap (slotHeap)
open BtcLean.Script.SignatureCache (Confused)
open BtcLean.Secp256k1 (Point)
open CoreSpend (Data Other Reached asked)
open Wide

variable {flags : Script.Flags} {coins : List Coin} {i : Nat} {tx : Tx} {input : TxIn}
  {coin : Coin} {encode : Point → Vector UInt8 64} {pair : Nat → Nat → Vector UInt8 64}
  {H : Heap (Data permissions)} {F : Flight H} {outer base : Library} {cells : Memory}
  {log : List (List UInt8)}

/-- The code and the data of the hash functions are in the memory with the table. -/
theorem linked_program (one : LoadedCache) (spent : LoadedInput coins i tx input coin)
    (h : Core.ShortHash) : CoreShortHash.Program h tablePermissions 0x6028
      (linkedCaller one cells flags coins i tx input coin).mem := by
  refine ((hash_program spent.small h).extend tableWithin ?_ ?_).frozen
    fun x fixed => hide_changes x (by_contra fun own => fixed (.inr own))
  · exact fun x read write => write.elim id fun own => absurd (tableBlind.readable x read) own
  · rintro x (read | own)
    · rcases read with h | h | h <;> omega
    · have := Core.CacheTableLoader.place own
      omega

/-- Every spend with the linked cache and hash functions, with any allocator that does not hand
out the caller's memory. The library `outer` has the functions that VerifyScript calls. The library
`base` has them on the whole memory, and the ones that the cache and the hash functions call. -/
theorem served_linked_hashed (one : LoadedCache)
    (all : Assumed permissions H F outer encode pair seat none)
    (below : CacheAssumed tablePermissions table imports base) (faithful : Faithful encode pair)
    (other : Other outer) (behind : Behind permissions table.regions
      (loadedCaller (some one) flags coins i tx input coin).mem outer base)
    (held : Reserved H (loadedCaller (some one) flags coins i tx input coin).mem)
    (room : H.room (loadedCaller (some one) flags coins i tx input coin).mem
      (0 + everyRequests flags input.scriptSig.code.val coin.output.scriptPubKey.code.val
        (tx.inputWitness i)))
    (spent : LoadedInput coins i tx input coin) (outputs : SpentLimits (coins.map Coin.output))
    (needs : flags.witness = true → flags.p2sh = true) (fields : table.Fields cells)
    (honest : table.Sound (one.cache.Stores (· ∈ log)) cells)
    (clear : ∀ t input', Visits (Step tablePermissions) base
        (linkedCaller one cells flags coins i tx input coin) t →
      asked one.cache t = some input' →
        ¬Confused (Passed tablePermissions base one.cache log
          (linkedCaller one cells flags coins i tx input coin)) input') :
    Leads tablePermissions base (linkedCaller one cells flags coins i tx input coin) fun v =>
      Judged flags coins i tx input coin v ∧ table.Fields v.mem ∧
        table.Sound (one.cache.Stores (Passed tablePermissions base one.cache log
          (linkedCaller one cells flags coins i tx input coin))) v.mem := by
  obtain ⟨raise, functions, cover, -⟩ := all.withHashes
  refine below.hashed behind importsApart tableBlind tableWithin (linked_program one spent)
    fun low srv behind' seen => ?_
  have more (input' : List UInt8) (h : Reached tablePermissions low one.cache log
      (linkedCaller one cells flags coins i tx input coin) input') : Passed tablePermissions base
        one.cache log (linkedCaller one cells flags coins i tx input coin) input' :=
    h.imp_right fun ⟨t, visited, same⟩ => ⟨t, seen t visited, same⟩
  exact (served_every_linked one raise functions cover faithful (withHashes_other other) srv behind'
    held room spent outputs needs fields honest fun t input' visited same bad =>
      clear t input' (seen t visited) same (bad.imp_right fun ⟨other, mem, equal⟩ =>
        ⟨other, more _ mem, equal⟩)).mono fun v done =>
          ⟨done.1, done.2.1, fun i lt => (done.2.2 i lt).mono more⟩

/-- For every spend and every honest table there are outside functions that meet
their contracts, and with them the real run returns the judgment. -/
theorem exists_linked_hashed (one : LoadedCache) (spent : LoadedInput coins i tx input coin)
    (outputs : SpentLimits (coins.map Coin.output))
    (needs : flags.witness = true → flags.p2sh = true) (fields : table.Fields cells)
    (honest : table.Sound (one.cache.Stores (· ∈ log)) cells) :
    ∃ (H : Heap (Data permissions)) (F : Flight H) (outer base : Library),
      Assumed permissions H F outer pointBytes pairBytes seat none ∧
      CacheAssumed tablePermissions table imports base ∧
      Behind permissions table.regions (loadedCaller (some one) flags coins i tx input coin).mem
        outer base ∧
      ((∀ t input', Visits (Step tablePermissions) base
          (linkedCaller one cells flags coins i tx input coin) t →
        asked one.cache t = some input' →
          ¬Confused (Passed tablePermissions base one.cache log
            (linkedCaller one cells flags coins i tx input coin)) input') →
        Leads tablePermissions base (linkedCaller one cells flags coins i tx input coin) fun v =>
          Judged flags coins i tx input coin v ∧ table.Fields v.mem ∧
            table.Sound (one.cache.Stores (Passed tablePermissions base one.cache log
              (linkedCaller one cells flags coins i tx input coin))) v.mem) := by
  let m := (loadedCaller (some one) flags coins i tx input coin).mem
  obtain ⟨raise, functions, cover⟩ := callerLibrary_covers m arenaData (by decide) (by decide)
    (by decide) pointBytes pairBytes
  obtain ⟨behind, srv⟩ := linkedLibrary_serves (p := tablePermissions) (T := table) (I := imports)
    (blank := m) tableBlind importsApart functions
    (callerLibrary_confined m arenaData (by decide) (by decide) (by decide) pointBytes pairBytes)
  have all := hashedLibrary_assumed raise functions cover (seat := seat)
    fun _ mem => absurd mem List.not_mem_nil
  have below := hashedLibrary_cache srv (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨by decide, by decide, by decide⟩)
  have whole := hashedLibrary_behind tableBlind tableWithin behind
  exact ⟨_, Flight.free _, _, _, all, below, whole,
    served_linked_hashed one all below faithful_example (hashedLibrary_other caller_other) whole
      (arenaReserved m) (SlotHeap.room_blank ((everyRequests_le spent).trans (by decide)))
      spent outputs needs fields honest⟩

end BtcLean.Impl.ISA.RV64.CoreScriptHash.Loaded
