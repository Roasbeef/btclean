import BtcLean.Impl.ISA.X86.Chain.IndexEntry
import BtcLean.Impl.ISA.X86.Chain.IndexInsert
import BtcLean.Impl.ISA.X86.Chain.IndexLink
import BtcLean.Impl.ISA.X86.Chain.IndexLookup
import BtcLean.Impl.ISA.X86.Chain.IndexSum

/-!
  # `BlockManager::AddToBlockIndex` in Core on x86-64

  Core calls this function for each header that passed the checks. The function
  hashes the header. If the table of all headers has the hash, the function
  returns the entry that is there. Otherwise it makes a new entry on top of the
  entry of the previous block.

  Checked claims:
  * `leads_addToBlockIndex`: the function returns the entry of the header. A new entry has the
    header, the height, the links and the work of its branch. It becomes the best entry if it
    has more work than the one before. The function leaves the entries of other headers alone.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Consensus.Pow (coreChainWork)
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain hiding Host IndexFrame IndexSite IndexCover insertParts wroteParts
  entryParts lateParts EntryRun EntryLinked bestParts joinParts new_entry LateRegs LastRegs
  index_best index_set handed_back Handed Reached reached leads_pause
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {M b best fs z c : Word}
  {n n' : Nat} {ks ks' : List Word} {name : Word → Hash256} {t : Shape} {key : Word → Word}
  {x : BlockHeader} {rest : Branch} {r u : Nat → Word} {m heap : Memory} {f g : Flags}
  {gone : List (Word × Nat)}

/-- The blocks that the insertion returned are parts of the table. -/
private theorem gone_part (old : gone = [] ∨ gone = oldArray (M + 480#64) b n) {q : Word × Nat}
    (mem : q ∈ gone) : q = (b, 8 * n) := by
  rcases old with rfl | rfl
  · exact absurd mem List.not_mem_nil
  · rw [oldArray] at mem
    split at mem
    · exact absurd mem List.not_mem_nil
    · exact List.mem_singleton.mp mem

/-- The insertion does not change other memory that is apart from the table. -/
private theorem insert_apart (old : gone = [] ∨ gone = oldArray (M + 480#64) b n) {s : Word × Nat}
    (table : ∀ q ∈ tableParts (M + 480#64) b n ks, Apart q s)
    (stack : Apart (r 4 - 4568#64, 4576) s) : ∀ q ∈ gone ++ insertParts M b n ks r, Apart q s := by
  intro q mem
  rcases List.mem_append.mp mem with mem | mem
  · rw [gone_part old mem]
    exact table _ (.tail _ (.head _))
  · rcases List.mem_cons.mp mem with rfl | mem
    · exact stack.mono (.head (by decide))
    · obtain ⟨a, inside, part⟩ := link_part mem
      exact (table a inside).mono part

/-- The steps from the linked entry to the return. -/
private theorem index_last (site : IndexSite p lib H M b n ks name t key x rest best fs r m)
    (run : EntryLinked p lib H M b n ks name t x rest fs r m z c n' ks' gone (insertCost ks) heap)
    (status : readLE heap (z + 128#64) 4 = 0#64) (regs : LateRegs M z r u)
    (u6 : u 6 = z + 80#64)
    (work : number heap (z + 80#64) 32 = coreChainWork (x :: rest.headers)) :
    Leads p lib ⟨coreAMD64AddToBlockIndexBase + 686#64, u, g, heap, fs⟩
      (Reached (coreAMD64AddToBlockIndexBase + 129#64) fs fun v out =>
        NewEntry (user p) H M b n ks name t key x rest best (r 2) m z c n' ks' gone
            (wroteParts M b n ks t r) (units (8 * (4 * ks.length + 32)) + 2) out ∧
          IndexFrame p fs r m out ∧ LastRegs z r v) := by
  have slot : readLE heap (r 2) 8 = best := by
    have copy : Copy m heap (r 2) (r 2) 8 := keeps_copy run.since.keeps site.slotTaken
      (insert_apart run.old (fun q mem => (site.slotGap q (by simp [indexParts, mem])).symm)
        (site.gap _ (.head _)))
    rw [← site.slotValue]
    x_fact
  have some := site.table.some
  have set : PointersAt (user p) H (M + 128#64) t key heap := site.set.across run.since
    (fun q mem => by rw [gone_part run.old mem]; dsimp only; omega) fun q mem s inside =>
      insert_apart run.old (fun a table => (site.setGap s inside a (.tail _ table)).symm)
        (site.gap s (by simp [indexParts, inside])) q mem
  refine (index_best site run status regs u6 work slot).bind fun ⟨_, v, g, mid, _⟩
    ⟨at_, base, first, valid, slot, regs⟩ => ?_
  obtain rfl := at_
  obtain rfl := base.symm
  dsimp only at first valid slot regs ⊢
  have own := run.own
  have stack := site.stack
  have slotOwn := site.slot
  have stackGap (q : Word × Nat) (mem : q ∈ setParts (M + 128#64) t.list) :
      Apart (r 4 - 4568#64, 4576) q := site.gap q (by simp [indexParts, mem])
  have within : ∀ s ∈ bestParts z r, ∃ q ∈ lateParts M z t r, Part s q := by
    simp only [bestParts, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true]
    exact ⟨⟨(z + 40#64, 152), by simp [lateParts], by region⟩,
      ⟨(r 2, 8), by simp [lateParts], .refl⟩, ⟨_, .head _, by region⟩⟩
  have step : Since H [] (bestParts z r) 0 heap mid := .changes first fun s mem => by
    obtain ⟨q, late, part⟩ := within s mem
    exact used_part (run.late site q late) part
  obtain ⟨frame, _, _⟩ := run.stays site step (changes_frozen (p := user p) first (by
    simpa using ⟨by region, by region, by region⟩)) within
  have set : PointersAt (user p) H (M + 128#64) t key mid := set.since step (by
    simp only [bestParts, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true]
    exact ⟨fun q mem => (run.fresh.apart (site.set.used q mem)).mono (by region),
      fun q mem => site.slotGap q (by simp [indexParts, mem]),
      fun q mem => (stackGap q mem).mono (by region)⟩)
  have taken : H.Owned mid (r 4 - 4568#64) 4576 := step.owned (run.kept
    (q := (r 4 - 4568#64, 4576)) site.stackTaken fun q mem => site.gap q (by
      simp [indexParts, mem]))
  have saved : readLE mid (r 4 - 272#64) 8 = z + 40#64 := by
    have nodeStack : Apart (r 4 - 4568#64, 4576) (z, 200) :=
      (run.fresh.apart site.stackTaken).symm
    have slotStack : Apart (r 4 - 4568#64, 4576) (r 2, 8) := site.gap _ (.head _)
    exact (read_copied (changes_copy first (List.forall_mem_cons.mpr ⟨by region,
      List.forall_mem_cons.mpr ⟨by region, List.forall_mem_singleton.mpr (by region)⟩⟩))).trans
        run.saved
  have room : ∃ k, H.room mid (k + 1) := by
    obtain ⟨k, room⟩ := site.room
    refine ⟨k, step.room _ (run.since.room _ ?_)⟩
    rw [show k + 1 + insertCost ks = k + (units (8 * (4 * ks.length + 32)) + 2) by
      change k + 1 + (1 + units _) = _
      omega]
    exact room
  refine (index_set site.host frame site.cover site.stack taken set stackGap saved regs room).mono
    fun s ⟨at_, base, joined, last, same, regs⟩ => ?_
  obtain ⟨entry, frame⟩ := new_entry site run work first valid slot joined last same
  exact ⟨at_, base, entry, frame, regs⟩

/-- The function returns the entry of the header `x`. The header belongs on top of the branch
`rest`. -/
theorem leads_addToBlockIndex
    (site : IndexSite p lib H M b n ks name t key x rest best fs r m) :
    Leads p lib ⟨coreAMD64AddToBlockIndexBase, r, f, m, fs⟩
      (Handed H ⟨coreAMD64AddToBlockIndexBase, r, f, m, fs⟩ (indexRanges M b n ks t r) fun q out =>
        (∃ y ∈ ks, name y = x.hash ∧ q 0 = y + 40#64 ∧ Frozen (user p) m out ∧
          Changes [(r 4 - 4568#64, 4568)] m out) ∨
        x.hash ∉ ks.map name ∧ ∃ z c n' ks' gone, q 0 = z + 40#64 ∧
          NewEntry (user p) H M b n ks name t key x rest best (r 2) m z c n' ks' gone
            (wroteParts M b n ks t r) (units (8 * (4 * ks.length + 32)) + 2) out) := by
  have link := site.link
  have host := site.host
  have found := index_lookup (f := f) site
  refine found.bind fun ⟨pc, u, g, heap, _⟩ ⟨base, frame, same, changes, u4, df, which⟩ => ?_
  obtain rfl := base.symm
  dsimp only at frame same changes u4 df which ⊢
  have low : Part (r 4 - 4568#64, 4568) (r 4 - 4568#64, 4576) := .head (by decide)
  rcases which with ⟨rfl, y, mem, named, u3⟩ | ⟨rfl, new, regs, u5, index, u13, spelled⟩
  · refine index_exit host link site.stack site.top frame u4 df ?_ fun q q0 => .inl ⟨y, mem, named,
      q0.trans u3, same, changes⟩
    exact (Heap.Keeps.changes changes (List.forall_mem_singleton.mpr
      (used_part site.stackTaken low))).parts (List.forall_mem_singleton.mpr ⟨_, .head _, .refl⟩)
  refine (index_node site frame same changes regs u5 index u13 spelled).bind
    fun ⟨_, u, g, heap, _⟩ ⟨at_, base, z, node, regs, u5, u7, u6, u2, u1, u8⟩ => ?_
  obtain rfl := at_
  obtain rfl := base.symm
  refine (index_insert site new node regs u7 u6 u2 u1 u8).bind fun ⟨_, u, g, heap, _⟩
    ⟨at_, base, c, n', ks', gone, added, regs, same5, u0⟩ => ?_
  obtain rfl := at_
  obtain rfl := base.symm
  refine (index_find site new added regs (same5.trans u5) u0).bind fun ⟨_, u, g, heap, _⟩
    ⟨at_, base, run, fields, named, previous, skip, height, status, saved, regs, parent⟩ => ?_
  obtain rfl := at_
  obtain rfl := base.symm
  refine (index_link site run fields named previous skip height status saved regs parent).bind
    fun ⟨_, u, g, heap, _⟩ ⟨at_, base, run, status, regs⟩ => ?_
  obtain rfl := at_
  obtain rfl := base.symm
  refine (index_proof site new run status regs).bind fun ⟨_, u, g, heap, _⟩ ⟨at_, base, run, status,
    regs, u5, proof⟩ => ?_
  obtain rfl := at_
  obtain rfl := base.symm
  refine (index_sum site new run status regs u5 proof).bind fun ⟨_, u, g, heap, _⟩ ⟨at_, base, run,
    status, regs, u6, work⟩ => ?_
  obtain rfl := at_
  obtain rfl := base.symm
  refine (index_last site run status regs u6 work).bind fun ⟨_, u, g, heap, _⟩ ⟨at_, base, entry,
    frame, u4, u3, df⟩ => ?_
  obtain rfl := at_
  obtain rfl := base.symm
  refine index_exit host link site.stack site.top frame u4 df (entry.since.keeps.parts
    fun q mem => ?_) fun q q0 => .inr ⟨new, z, c, n', ks', gone, q0.trans u3, entry⟩
  simp only [indexRanges, List.mem_cons]
  rcases List.mem_append.mp mem with mem | mem
  · rw [gone_part entry.old mem]
    exact ⟨_, .inr (.inr (by simp [indexParts, tableParts])), .refl⟩
  simp only [wroteParts, List.mem_cons, List.mem_append] at mem
  rcases mem with rfl | rfl | mem | mem
  · exact ⟨_, .inl rfl, .refl⟩
  · exact ⟨_, .inr (.inl rfl), .refl⟩
  · obtain ⟨a, inside, part⟩ := link_part mem
    exact ⟨a, .inr (.inr (by simp [indexParts, inside])), part⟩
  · exact ⟨q, .inr (.inr (by simp [indexParts, mem])), .refl⟩

end BtcLean.Impl.ISA.X86.Chain
