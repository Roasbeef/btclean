import BtcLean.Impl.ISA.RV64.Chain.AcceptHeader.Decides
import BtcLean.Impl.ISA.RV64.Chain.CoreModel.Fitting
import BtcLean.Impl.ISA.RV64.Chain.CoreModel.HeaderLibrary
import BtcLean.Impl.ISA.RV64.Chain.CoreModel.IndexMemory

/-!
  # The assumptions about `AcceptBlockHeader` can hold together

  The theorem about `AcceptBlockHeader` of Core assumes contracts for the outside functions,
  loaded code, a correct index and a caller that has prepared a call. This module gives one
  library, one memory and one allocator with all of this. The node knows the first block of its
  network alone. The network, the header and the time of the clock are free. So the assumptions
  do not contradict each other.

  Checked claims:
  * `exists_acceptBlockHeader`: all assumptions of `leads_acceptBlockHeader` hold at once.
  * `runs_acceptBlockHeader`: in this memory the function returns true exactly for the first block
    and for each header that satisfies the header rule on top of it and the clock rule.
  * `runs_mainnet`: the same for the main network.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.CoreModel

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open AcceptHeader
open Wide

/-- The registers of the call. The caller saw enough work if `enough` is not zero. -/
def headerRegs (enough : Word) : Nat → Word
  | 2 => stackAt
  | 10 => managerWord
  | 11 => BitVec.ofNat 64 headerAt
  | 12 => stateAt
  | 13 => placeAt
  | 14 => enough
  | _ => 0

private theorem arena_own (i : Nat) (lt : i < 2 ^ 46) :
    Data indexAccess (arena + Tokenizer.word i) :=
  arena_sealed (S := entrySeal nodeWord) (by decide) i lt

/-- The allocator of the model. -/
abbrev indexHeap (blank : Memory) : Heap (Data indexAccess) := arenaHeap arena_own blank

variable {P : HeaderChainParams} {x : BlockHeader} {enough : Word} {now : Nat}

private theorem model_site (fit : Fitting P) {lib : Library}
    (host : Host indexAccess lib guard (first (indexMemory P x))) :
    AcceptHeader.Site indexAccess indexAccess lib (indexHeap (first (indexMemory P x))) P
      P.genesis.hash (firstIndex P) x guard (BitVec.ofNat 64 paramsAt) managerWord
      (acceptCost (firstIndex P)) (headerRegs enough) (first (indexMemory P x)) := by
  have stack : Owned indexAccess.readable indexAccess.writable 16 (stackAt - 17792#64, 17792) :=
    index_own (by decide) (by decide) (by decide) (by decide)
  have taken : (indexHeap (first (indexMemory P x))).Owned (first (indexMemory P x))
      (stackAt - 17792#64) 17792 := arenaHeap_owned (by decide)
  have place : Owned indexAccess.readable indexAccess.writable 8 (placeAt, 8) :=
    index_own (by decide) (by decide) (by decide) (by decide)
  have placeTaken : (indexHeap (first (indexMemory P x))).Owned (first (indexMemory P x))
      placeAt 8 := arenaHeap_owned (by decide)
  have gap1 : Apart (stackAt - 17792#64, 17792) (stateAt, 72) := clear_apart (by decide)
  have gap2 : Apart (stackAt - 17792#64, 17792) (placeAt, 8) := clear_apart (by decide)
  have gap3 : Apart (stateAt, 72) (placeAt, 8) := clear_apart (by decide)
  have placed := extra_placed (indexMemory_fit (P := P) (x := x))
  have gap := index_apart (P := P) (l := [(stackAt - 17792#64, 17792), (stateAt, 72),
    (placeAt, 8)]) (by decide)
  have first := index_first placed
  have few : 0 + acceptCost (firstIndex P) ≤ 2 ^ 29 := by
    change 0 + (units (8 * (4 * 1 + 32)) + 2 + 1 + 64) ≤ 2 ^ 29
    decide
  exact {
    host := host
    code := index_code
    link := rfl
    stack := stack
    stackTaken := taken
    r10 := rfl
    header := index_header placed
    manager := index_manager placed fit.limit fit.positive fit.whole fit.short fit.bip34 fit.bip65
      fit.bip66
    first := first.1
    firstValue := first.2
    state := index_state placed
    stateGap := gap1
    place := fun _ => ⟨place, placeTaken, gap2, gap3⟩
    index := index_at placed
    indexGap := fun q mem => ⟨gap _ (.head _) q mem, gap _ (.tail _ (.head _)) q mem,
      fun _ => gap _ (.tail _ (.tail _ (.head _))) q mem⟩
    known := .head _
    room := ⟨0, arenaHeap_room few⟩ }

/-- All assumptions of the theorem about `AcceptBlockHeader` hold together. -/
theorem exists_acceptBlockHeader (fit : Fitting P) (x : BlockHeader) (enough : Word)
    (small : now < 2 ^ 33) :
    ∃ (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell a c log : Word)
      (r : Nat → Word) (m : Memory), r 14 = enough ∧
        AcceptHeader.Site p p lib H P P.genesis.hash (firstIndex P) x cell a c
          (acceptCost (firstIndex P)) r m ∧
        Cover p lib H (· = now) log c ∧
        ∀ y ∈ (firstIndex P).nodes, readLE m (y + 128#64) 4 &&& 96#64 = 0#64 := by
  have good : Allocator indexAccess (indexHeap (first (indexMemory P x))) := arenaHeap_allocator
  have cover := header_cover (shows := (· = now)) (log := 0#64) (c := managerWord) good rfl small
  have base := host (lib := coreLibrary (coreHeap (first (indexMemory P x))) (· = 0))
    (indexMemory_fit (P := P) (x := x)) (fun _ _ => coreLibrary_frozen arena_allocator)
    (coreLibrary_covers (shows := (· = 0)) (now := 0) arena_allocator rfl (by decide) .bytes)
  refine ⟨indexAccess, headerLibrary (indexHeap (first (indexMemory P x))) (· = now) 0#64
    managerWord, indexHeap (first (indexMemory P x)), guard, BitVec.ofNat 64 paramsAt, managerWord,
    0#64, headerRegs enough, first (indexMemory P x), rfl, model_site fit ?_, cover,
    List.forall_mem_singleton.mpr
      (index_clean (extra_placed indexMemory_fit))⟩
  exact {
    slot := base.slot
    slotFixed := fun y hit write => base.slotFixed y hit write.1
    slotValue := base.slotValue
    guard := base.guard
    guardFixed := fun y hit write => base.guardFixed y hit write.1
    keep := fun _ _ => headerLibrary_frozen good
    bytes := headerLibrary_covers (shows := (· = now)) good rfl small .bytes
    null := base.null }

/-- A node that knows the first block of its network alone decides about the header `x`. A0 is one
exactly if `x` is this block, or if `x` satisfies the header rule on top of it and is not too far
ahead of the clock. -/
theorem runs_acceptBlockHeader (fit : Fitting P) (x : BlockHeader) (small : now < 2 ^ 33) :
    ∃ (p : Permissions) (lib : Library) (H : Heap (Data p)) (c : Word) (r : Nat → Word)
      (m : Memory), HeaderAt p (r 11) x m ∧ HeaderIndexAt p H c (firstIndex P) m ∧
      Leads p lib ⟨coreRV64AcceptBlockHeaderBase, r, m⟩
        (Handed H ⟨coreRV64AcceptBlockHeaderBase, r, m⟩
          (ownParts r ++ (firstIndex P).parts c) fun q _ => q 10 = 1#64 ↔
            x.hash = P.genesis.hash ∨
              P.headerRule.Holds ([P.genesis], x) ∧ futureTimeRule.Holds (now, x)) := by
  obtain ⟨p, lib, H, cell, a, c, log, r, m, enough, site, cover, clean⟩ :=
    exists_acceptBlockHeader fit x 1#64 small
  refine ⟨p, lib, H, c, r, m, site.header, site.index,
    (leads_acceptBlockHeader site cover (by change 1 + 1 < _; decide)).mono fun t done => ?_⟩
  refine ⟨done.toBack, done.keeps, ?_⟩
  refine (done.out.2.decides site.index clean rfl (by rw [enough]; decide)).trans ?_
  simp only [HeaderIndex.Has, firstIndex, HeaderIndex.name, HeaderIndex.branch, List.map_cons,
    List.map_nil, List.mem_singleton, exists_eq_left]

/-- On the main network a node that knows the first block alone accepts exactly this block and the
headers that satisfy the rules on top of it. -/
theorem runs_mainnet (x : BlockHeader) (small : now < 2 ^ 33) :
    ∃ (p : Permissions) (lib : Library) (H : Heap (Data p)) (c : Word) (r : Nat → Word)
      (m : Memory), HeaderAt p (r 11) x m ∧ HeaderIndexAt p H c (firstIndex .mainnet) m ∧
      Leads p lib ⟨coreRV64AcceptBlockHeaderBase, r, m⟩
        (Handed H ⟨coreRV64AcceptBlockHeaderBase, r, m⟩
          (ownParts r ++ (firstIndex .mainnet).parts c) fun q _ => q 10 = 1#64 ↔
            x.hash = HeaderChainParams.mainnet.genesis.hash ∨
              HeaderChainParams.mainnet.headerRule.Holds ([HeaderChainParams.mainnet.genesis], x) ∧
                futureTimeRule.Holds (now, x)) :=
  runs_acceptBlockHeader mainnet_fitting x small

end BtcLean.Impl.ISA.RV64.Chain.CoreModel
