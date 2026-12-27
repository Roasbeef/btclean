import BtcLean.Impl.ISA.RV64.Chain.CoreModel.RunsAcceptBlockHeader
import BtcLean.Impl.ISA.X86.Chain.AcceptHeader.Decides
import BtcLean.Impl.ISA.X86.Chain.CoreModel.CallMemory
import BtcLean.Impl.ISA.X86.Chain.CoreModel.HeaderLibrary
import BtcLean.Impl.ISA.X86.Chain.CoreModel.IndexMemory

/-!
  # A run of `AcceptBlockHeader` of Bitcoin Core on x86-64

  Here all assumptions of the theorem about the function hold together. So a memory, a library
  and an allocator exist that satisfy them, for each new header.

  Checked claims:
  * `exists_acceptBlockHeader`: the assumptions can be met.
  * `runs_acceptBlockHeader`: a node that knows the first block of its network alone decides about
    a new header. It returns true exactly if the header satisfies the rules of the
    specification.
  * `runs_mainnet`: so it does for the parameters of the main network.
-/

namespace BtcLean.Impl.ISA.X86.Chain.CoreModel

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (FreshState HeaderAt HeaderIndex HeaderIndexAt)
open BtcLean.Impl.ISA.RV64.Chain.CoreModel (Fitting arenaHeap_owned arenaHeap_room clear_apart
  firstIndex headerAt indexMemory indexMemory_below index_apart index_clean index_first
  index_header index_manager index_own mainnet_fitting managerWord paramsAt placeAt stateAt)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Consensus
open AcceptHeader
open Wide

/-- The registers at the start. RDI is the manager, RSI the new header, RDX the state, RCX the
place for the entry and R8 says whether the caller saw enough work. All other registers are zero,
and so is the direction flag. -/
private def headerRegs (enough : Word) : Nat → Word
  | 1 => placeAt
  | 2 => stateAt
  | 4 => entryAt
  | 6 => BitVec.ofNat 64 headerAt
  | 7 => managerWord
  | 8 => enough
  | _ => 0

variable {P : HeaderChainParams} {x : BlockHeader} {enough : Word} {now : Nat}

private theorem own_index {a : Word} {k al : Nat} (aligned : a.toNat % al = 0)
    (above : RV64.Chain.CoreModel.high ≤ a.toNat) (low : a.toNat + k ≤ 2 ^ 47)
    (gap : ((RV64.Chain.entrySeal RV64.Chain.CoreModel.nodeWord).all
      fun s => RV64.Chain.CoreModel.clear s (a, k)) = true) :
    Owned (reads indexRights) (writes indexRights) al (a, k) := by
  have h := index_own aligned above low gap
  rw [← index_user] at h
  exact h

private theorem model_site (fit : Fitting P) {lib : Library}
    (host : Host indexRights lib thread) :
    AcceptHeader.Site indexRights (user indexRights) lib
      (indexHeap (first (indexMemory P x))) P P.genesis.hash (firstIndex P) x thread
      (BitVec.ofNat 64 paramsAt) managerWord (acceptCost (firstIndex P)) (headerRegs enough)
      (first (indexMemory P x)) := by
  have stack : Owned (reads indexRights) (writes indexRights) 16
      (entryAt - 17448#64, 17448) := own_index (by decide) (by decide) (by decide) (by decide)
  have taken : (indexHeap (first (indexMemory P x))).Owned (first (indexMemory P x))
      (entryAt - 17448#64) 17456 := arenaHeap_owned (by decide)
  have place : Owned (reads indexRights) (writes indexRights) 8 (placeAt, 8) :=
    own_index (by decide) (by decide) (by decide) (by decide)
  have placeTaken : (indexHeap (first (indexMemory P x))).Owned (first (indexMemory P x))
      placeAt 8 := arenaHeap_owned (by decide)
  have gap1 : Apart (entryAt - 17448#64, 17456) (stateAt, 72) := clear_apart (by decide)
  have gap2 : Apart (entryAt - 17448#64, 17456) (placeAt, 8) := clear_apart (by decide)
  have gap3 : Apart (stateAt, 72) (placeAt, 8) := clear_apart (by decide)
  have placed := index_placed (P := P) (x := x)
  have gap := index_apart (P := P) (l := [(entryAt - 17448#64, 17456), (stateAt, 72),
    (placeAt, 8)]) (by decide)
  have few : 0 + acceptCost (firstIndex P) ≤ 2 ^ 29 := by
    change 0 + (units (8 * (4 * 1 + 32)) + 2 + 1 + 64) ≤ 2 ^ 29
    decide
  exact {
    host := host
    code := index_code
    link := call_link indexMemory_below
    df := by simp [Forward, headerRegs]
    stack := stack
    top := call_top
    stackTaken := taken
    r7 := rfl
    header := by rw [index_user]; exact index_header placed
    manager := by
      rw [index_user]
      exact index_manager placed fit.limit fit.positive fit.whole fit.short fit.bip34 fit.bip65
        fit.bip66
    first := by rw [index_user]; exact (index_first placed).1
    firstValue := (index_first placed).2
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
    ∃ (p : Permissions) (lib : Library) (H : Heap (UserData p)) (fs a c log : Word)
      (r : Nat → Word) (m : Memory), r 8 = enough ∧
        AcceptHeader.Site p (user p) lib H P P.genesis.hash (firstIndex P) x fs a c
          (acceptCost (firstIndex P)) r m ∧
        AcceptHeader.Cover p lib H (· = now) log c ∧
        ∀ y ∈ (firstIndex P).nodes, readLE m (y + 128#64) 4 &&& 96#64 = 0#64 := by
  have good : Allocator indexRights (indexHeap (first (indexMemory P x))) := index_allocator
  have cover := header_cover (shows := (· = now)) (log := 0#64) (c := managerWord) good rfl small
  have base := model_host (blank := first (indexMemory P x))
  refine ⟨indexRights, headerLibrary (indexHeap (first (indexMemory P x))) (· = now) 0#64
    managerWord, indexHeap (first (indexMemory P x)), thread, BitVec.ofNat 64 paramsAt,
    managerWord, 0#64, headerRegs enough, first (indexMemory P x), rfl, model_site fit ?_, cover,
    List.forall_mem_singleton.mpr (index_clean index_placed)⟩
  exact {
    guard := base.guard
    guardFixed := fun y hit write => base.guardFixed y hit ⟨write.1, write.2.1⟩
    keep := fun _ _ => headerLibrary_frozen good
    bytes := headerLibrary_covers (shows := (· = now)) good rfl small .bytes
    null := base.null }

/-- A node that knows the first block of its network alone decides about the header `x`. RAX is
one exactly if `x` is this block, or if `x` satisfies the header rule on top of it and is not too
far ahead of the clock. -/
theorem runs_acceptBlockHeader (fit : Fitting P) (x : BlockHeader) (small : now < 2 ^ 33) :
    ∃ (p : Permissions) (lib : Library) (H : Heap (UserData p)) (c fs : Word)
      (r : Nat → Word) (m : Memory), HeaderAt (user p) (r 6) x m ∧
      HeaderIndexAt (user p) H c (firstIndex P) m ∧ ∀ f : Flags,
      Leads p lib ⟨coreAMD64AcceptBlockHeaderBase, r, f, m, fs⟩
        (Handed H ⟨coreAMD64AcceptBlockHeaderBase, r, f, m, fs⟩
          (ownParts r ++ (firstIndex P).parts c) fun q _ => q 0 = 1#64 ↔
            x.hash = P.genesis.hash ∨
              P.headerRule.Holds ([P.genesis], x) ∧ futureTimeRule.Holds (now, x)) := by
  obtain ⟨p, lib, H, fs, a, c, log, r, m, enough, site, cover, clean⟩ :=
    exists_acceptBlockHeader fit x 1#64 small
  refine ⟨p, lib, H, c, fs, r, m, site.header, site.index, fun f =>
    (leads_acceptBlockHeader site cover (by change 1 + 1 < _; decide)).mono fun t done => ?_⟩
  refine ⟨done.toBack, done.keeps, ?_⟩
  refine (done.out.2.decides site.index clean rfl
    (by rw [enoughWork, enough]; decide)).trans ?_
  simp only [HeaderIndex.Has, firstIndex, HeaderIndex.name, HeaderIndex.branch, List.map_cons,
    List.map_nil, List.mem_singleton, exists_eq_left]

/-- On the main network a node that knows the first block alone accepts exactly this block and the
headers that satisfy the rules on top of it. -/
theorem runs_mainnet (x : BlockHeader) (small : now < 2 ^ 33) :
    ∃ (p : Permissions) (lib : Library) (H : Heap (UserData p)) (c fs : Word)
      (r : Nat → Word) (m : Memory), HeaderAt (user p) (r 6) x m ∧
      HeaderIndexAt (user p) H c (firstIndex .mainnet) m ∧ ∀ f : Flags,
      Leads p lib ⟨coreAMD64AcceptBlockHeaderBase, r, f, m, fs⟩
        (Handed H ⟨coreAMD64AcceptBlockHeaderBase, r, f, m, fs⟩
          (ownParts r ++ (firstIndex .mainnet).parts c) fun q _ => q 0 = 1#64 ↔
            x.hash = HeaderChainParams.mainnet.genesis.hash ∨
              HeaderChainParams.mainnet.headerRule.Holds ([HeaderChainParams.mainnet.genesis], x) ∧
                futureTimeRule.Holds (now, x)) :=
  runs_acceptBlockHeader mainnet_fitting x small

end BtcLean.Impl.ISA.X86.Chain.CoreModel
