import BtcLean.Impl.ISA.RV64.CacheLinked
import BtcLean.Impl.ISA.RV64.CacheOutside
import BtcLean.Impl.ISA.RV64.CacheTableLoaded
import BtcLean.Impl.ISA.RV64.CoreEverySpendLoaded

/-!
  # Every spend and the code of the signature cache in one memory on RV64

  The memory is the one of `CoreEverySpendLoaded` with a table of 524,288
  entries. The checker has a signature cache, and it may store new entries. The
  code of the cache runs on this table.

  Checked claims:
  * `served_every_linked`: for every spend in this memory the call returns the
    judgment of `scriptCheck` and stores the code of the reference error. The
    table still holds only digests of valid signatures' inputs.
  * `exists_every_linked`: there are outside functions for which this holds. So
    the conditions of `agree_every_linked` can be met together, for every spend
    that fits in the memory and for every honest table.
  * `exists_every_fresh`: also for the table of a new cache.

  One condition remains. It is about SHA-256, not about the code: an input that
  this run asks the cache about has neither the zero digest nor the digest of
  another such input or of a logged one.

  Limits: each script has at most 10,000 bytes. All other sizes in `LoadedInput`
  and `SpentLimits` follow from the weight limit of a block, see
  `Core/LoadedBlock`. One hart runs. The functions of the C and C++ libraries, the locks and the
  secp256k1 library are contracts.
-/

namespace BtcLean.Impl.ISA.RV64.CoreScriptHash.Loaded

open BtcLean.Impl.Btcd.RiscV (Memory State)
open BtcLean.Impl.ISA.Core (LoadedCache)
open BtcLean.Impl.ISA.Core.CacheTableLoader (table exists_cells soundPut)
open BtcLean.Impl.ISA.Core.SecpParse (Faithful pointBytes pairBytes faithful_example)
open BtcLean.Impl.ISA.Core.TaprootLoader (SpentLimits)
open BtcLean.Impl.ISA.Core.WitnessLoader (LoadedInput)
open BtcLean.Impl.ISA.SlotHeap (slotHeap)
open BtcLean.Script.SignatureCache (Confused)
open BtcLean.Secp256k1 (Point)
open CacheTables (Installed Serves)
open CoreSpend (Data Other Reached asked throwLibrary withVerifiers withVerifiers_ecdsa
  withVerifiers_outer withVerifiers_schnorr)

variable {flags : Script.Flags} {coins : List Coin} {i : Nat} {tx : Tx} {input : TxIn}
  {coin : Coin} {encode : Point → Vector UInt8 64} {pair : Nat → Nat → Vector UInt8 64}
  {H : Heap (Data permissions)} {F : Flight H} {outer low : Library} {cells : Memory}
  {log : List (List UInt8)}

/-- The lock functions of the concrete memory have addresses of their own. -/
private theorem importsApart : Imported imports := by
  simp only [Imported, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
    and_true]
  exact ⟨⟨by decide, by decide, by decide⟩, ⟨by decide, by decide, by decide⟩, by decide, by decide,
    by decide⟩

/-- The caller with a signature cache and the bytes `cells` of its table. -/
abbrev linkedCaller (one : LoadedCache) (cells : Memory) (flags : Script.Flags)
    (coins : List Coin) (i : Nat) (tx : Tx) (input : TxIn) (coin : Coin) : State :=
  withTable cells (loadedCaller (some one) flags coins i tx input coin)

/-- The judgment depends on nothing in the table. -/
theorem Judged.of_hidden {blank : Memory} {v : State}
    (h : Judged flags coins i tx input coin (hidden table.regions blank v)) :
    Judged flags coins i tx input coin v := by
  refine ⟨h.1, h.2.1, h.2.2.1, (hide_read ?_).symm.trans h.2.2.2⟩
  intro r mem j lt
  refine Core.CacheTableLoader.elsewhere (.inl ?_) r mem
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (0x282d0 : Btcd.RiscV.Word).toNat = 0x282d0 from
    rfl]
  omega

/-- Every spend, with any allocator that does not hand out the caller's memory.
The library `outer` has the functions that the callers of the cache use. The
library `low` has them on the whole memory. -/
theorem served_every_linked (one : LoadedCache)
    (raise : outer.Covers (throwLibrary H F))
    (functions : Outside permissions H outer encode pair)
    (cover : outer.Covers (XOnly.library permissions encode)) (faithful : Faithful encode pair)
    (other : Other outer) (srv : Serves low tablePermissions table imports)
    (behind : Behind permissions table.regions
      (loadedCaller (some one) flags coins i tx input coin).mem outer low)
    (held : Reserved H (loadedCaller (some one) flags coins i tx input coin).mem)
    (room : H.room (loadedCaller (some one) flags coins i tx input coin).mem
      (0 + everyRequests flags input.scriptSig.code.val coin.output.scriptPubKey.code.val
        (tx.inputWitness i)))
    (spent : LoadedInput coins i tx input coin) (outputs : SpentLimits (coins.map Coin.output))
    (needs : flags.witness = true → flags.p2sh = true) (fields : table.Fields cells)
    (honest : table.Sound (one.cache.Stores (· ∈ log)) cells)
    (clear : ∀ t input', Visits (CheckedStep tablePermissions) low
        (linkedCaller one cells flags coins i tx input coin) t →
      asked one.cache t = some input' →
        ¬Confused (Reached tablePermissions low one.cache log
          (linkedCaller one cells flags coins i tx input coin)) input') :
    Served tablePermissions low (fun v => Judged flags coins i tx input coin v ∧
        table.Fields v.mem ∧ table.Sound (one.cache.Stores (Reached tablePermissions low one.cache
          log (linkedCaller one cells flags coins i tx input coin))) v.mem)
      (linkedCaller one cells flags coins i tx input coin) := by
  have old {part : Library} (c : outer.Covers part) :
      (withVerifiers permissions H Core.CacheLoader.seat.place one.cache outer).Covers part :=
    withVerifiers_outer other c
  have run := served_every_answers (seen := some one) (known := none) (old raise)
    ⟨old functions.heap, old functions.sha, old functions.secp, old functions.short,
      old functions.compare, old functions.guards⟩ (old cover) faithful
    (.verifiers one (withVerifiers_ecdsa other) (withVerifiers_schnorr other)) held room spent
    outputs needs
  rw [← tableHidden (cells := cells)
    (s := loadedCaller (some one) flags coins i tx input coin)] at run
  exact (CoreSpend.Served.cached run srv behind other functions.heap functions.secp cover faithful
    (installed spent fields) (soundPut honest) clear).mono fun v done =>
      ⟨.of_hidden (.of_none done.1), done.2.1.fields, done.2.2⟩

/-- For every spend and every honest table there are outside functions that meet
their contracts, and with them the call returns the judgment. -/
theorem exists_every_linked (one : LoadedCache) (spent : LoadedInput coins i tx input coin)
    (outputs : SpentLimits (coins.map Coin.output))
    (needs : flags.witness = true → flags.p2sh = true) (fields : table.Fields cells)
    (honest : table.Sound (one.cache.Stores (· ∈ log)) cells) :
    ∃ (H : Heap (Data permissions)) (F : Flight H) (outer low : Library),
      outer.Covers (throwLibrary H F) ∧ Outside permissions H outer pointBytes pairBytes ∧
      outer.Covers (XOnly.library permissions pointBytes) ∧
      Behind permissions table.regions (loadedCaller (some one) flags coins i tx input coin).mem
        outer low ∧ Serves low tablePermissions table imports ∧
      ((∀ t input', Visits (CheckedStep tablePermissions) low
          (linkedCaller one cells flags coins i tx input coin) t →
        asked one.cache t = some input' →
          ¬Confused (Reached tablePermissions low one.cache log
            (linkedCaller one cells flags coins i tx input coin)) input') →
        Served tablePermissions low (fun v => Judged flags coins i tx input coin v ∧
            table.Fields v.mem ∧ table.Sound (one.cache.Stores (Reached tablePermissions low
              one.cache log (linkedCaller one cells flags coins i tx input coin))) v.mem)
          (linkedCaller one cells flags coins i tx input coin)) := by
  let m := (loadedCaller (some one) flags coins i tx input coin).mem
  obtain ⟨raise, functions, cover⟩ := callerLibrary_covers m arenaData (by decide) (by decide)
    (by decide) pointBytes pairBytes
  obtain ⟨behind, srv⟩ := linkedLibrary_serves (p := tablePermissions) (T := table) (I := imports)
    (blank := m) tableBlind importsApart functions
    (callerLibrary_confined m arenaData (by decide) (by decide) (by decide) pointBytes pairBytes)
  exact ⟨_, Flight.free _, _, _, raise, functions, cover, behind, srv,
    served_every_linked one raise functions cover faithful_example caller_other srv behind
      (arenaReserved m) (SlotHeap.room_blank ((everyRequests_le spent).trans (by decide)))
      spent outputs needs fields honest⟩

/-- A new cache has an honest table. So the theorem covers a first run that
finds no entry and stores the ones that it checks. -/
theorem exists_every_fresh (one : LoadedCache) (spent : LoadedInput coins i tx input coin)
    (outputs : SpentLimits (coins.map Coin.output))
    (needs : flags.witness = true → flags.p2sh = true) :
    ∃ (cells : Memory) (H : Heap (Data permissions)) (F : Flight H) (outer low : Library),
      outer.Covers (throwLibrary H F) ∧ Outside permissions H outer pointBytes pairBytes ∧
      outer.Covers (XOnly.library permissions pointBytes) ∧
      Behind permissions table.regions (loadedCaller (some one) flags coins i tx input coin).mem
        outer low ∧ Serves low tablePermissions table imports ∧
      ((∀ t input', Visits (CheckedStep tablePermissions) low
          (linkedCaller one cells flags coins i tx input coin) t →
        asked one.cache t = some input' →
          ¬Confused (Reached tablePermissions low one.cache []
            (linkedCaller one cells flags coins i tx input coin)) input') →
        Served tablePermissions low (fun v => Judged flags coins i tx input coin v ∧
            table.Fields v.mem ∧ table.Sound (one.cache.Stores (Reached tablePermissions low
              one.cache [] (linkedCaller one cells flags coins i tx input coin))) v.mem)
          (linkedCaller one cells flags coins i tx input coin)) :=
  have ⟨cells, fields, honest⟩ := exists_cells one.cache (· ∈ [])
  ⟨cells, exists_every_linked one spent outputs needs fields honest⟩

end BtcLean.Impl.ISA.RV64.CoreScriptHash.Loaded
