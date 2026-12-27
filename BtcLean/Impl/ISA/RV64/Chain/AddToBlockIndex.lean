import BtcLean.Impl.ISA.RV64.Chain.IndexEntry
import BtcLean.Impl.ISA.RV64.Chain.IndexInsert
import BtcLean.Impl.ISA.RV64.Chain.IndexLink
import BtcLean.Impl.ISA.RV64.Chain.IndexLookup
import BtcLean.Impl.ISA.RV64.Chain.IndexSum

/-!
  # `BlockManager::AddToBlockIndex` in Core on RV64

  Core calls this function for each header that passed the checks. The function
  hashes the header. If the table of all headers has the hash, the function
  returns the entry that is there. Otherwise it makes a new entry on top of the
  entry of the previous block.

  Checked claims:
  * `leads_addToBlockIndex`: the function returns the entry of the header. A new entry has the
    header, the height, the links and the work of its branch. It becomes the best entry if it
    has more work than the one before. The function leaves the entries of other headers alone.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Consensus.Pow (coreChainWork)
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {M b best cell z c : Word}
  {n n' : Nat} {ks ks' : List Word} {name : Word → Hash256} {t : Shape} {key : Word → Word}
  {x : BlockHeader} {rest : Branch} {r u : Nat → Word} {m heap : Memory}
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
    (stack : Apart (r 2 - 5088#64, 5088) s) : ∀ q ∈ gone ++ insertParts M b n ks r, Apart q s := by
  intro q mem
  rcases List.mem_append.mp mem with mem | mem
  · rw [gone_part old mem]
    exact table _ (.tail _ (.head _))
  · rcases List.mem_cons.mp mem with rfl | mem
    · exact stack
    · obtain ⟨a, inside, part⟩ := link_part mem
      exact (table a inside).mono part

/-- The steps from the linked entry to the return. -/
private theorem index_last (site : IndexSite p lib H M b n ks name t key x rest best cell r m)
    (run : EntryLinked p lib H M b n ks name t x rest cell r m z c n' ks' gone (insertCost ks) heap)
    (status : readLE heap (z + 128#64) 4 = 0#64) (regs : LateRegs cell M z r u)
    (u10 : u 10 = z + 80#64)
    (work : number heap (z + 80#64) 32 = coreChainWork (x :: rest.headers)) :
    Leads p lib ⟨coreRV64AddToBlockIndexBase + 554#64, u, heap⟩
      (Reached (coreRV64AddToBlockIndexBase + 100#64) fun v out =>
        NewEntry p H M b n ks name t key x rest best (r 12) m z c n' ks' gone
            (wroteParts M b n ks t r) (units (8 * (4 * ks.length + 32)) + 2) out ∧
          IndexFrame p lib cell r out ∧ LastRegs cell z r v) := by
  have slot : readLE heap (r 12) 8 = best := by
    have copy : Copy m heap (r 12) (r 12) 8 := keeps_copy run.since.keeps site.slotTaken
      (insert_apart run.old (fun q mem => (site.slotGap q (by simp [indexParts, mem])).symm)
        (site.gap _ (.head _)))
    rw [← site.slotValue]
    rv_fact
  have some := site.table.some
  have set : PointersAt p H (M + 128#64) t key heap := site.set.across run.since
    (fun q mem => by rw [gone_part run.old mem]; dsimp only; omega) fun q mem s inside =>
      insert_apart run.old (fun a table => (site.setGap s inside a (.tail _ table)).symm)
        (site.gap s (by simp [indexParts, inside])) q mem
  refine (index_best site run status regs u10 work slot).bind fun ⟨_, v, mid⟩
    ⟨at_, first, valid, slot, regs⟩ => ?_
  obtain rfl := at_
  have own := run.own
  have stack := site.stack
  have slotOwn := site.slot
  have stackGap (q : Word × Nat) (mem : q ∈ setParts (M + 128#64) t.list) :
      Apart (r 2 - 5088#64, 5088) q := site.gap q (by simp [indexParts, mem])
  have within : ∀ s ∈ bestParts z r, ∃ q ∈ lateParts M z t r, Part s q := by
    simp only [bestParts, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true]
    exact ⟨⟨(z + 40#64, 152), by simp [lateParts], by region⟩,
      ⟨(r 12, 8), by simp [lateParts], .refl⟩, ⟨_, .head _, by region⟩⟩
  have step : Since H [] (bestParts z r) 0 heap mid := .changes first fun s mem => by
    obtain ⟨q, late, part⟩ := within s mem
    exact used_part (run.late site q late) part
  obtain ⟨frame, _, _⟩ := run.stays site step (changes_frozen first (by
    simpa using ⟨by region, by region, by region⟩)) within
  have set : PointersAt p H (M + 128#64) t key mid := set.since step (by
    simp only [bestParts, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true]
    exact ⟨fun q mem => (run.fresh.apart (site.set.used q mem)).mono (by region),
      fun q mem => site.slotGap q (by simp [indexParts, mem]),
      fun q mem => (stackGap q mem).mono (by region)⟩)
  have taken : H.Owned mid (r 2 - 5088#64) 5088 := step.owned (run.kept
    (q := (r 2 - 5088#64, 5088)) site.stackTaken fun q mem => site.gap q (by
      simp [indexParts, mem]))
  have saved : readLE mid (r 2 - 320#64) 8 = z + 40#64 := by
    have nodeStack : Apart (r 2 - 5088#64, 5088) (z, 200) :=
      (run.fresh.apart site.stackTaken).symm
    have slotStack : Apart (r 2 - 5088#64, 5088) (r 12, 8) := site.gap _ (.head _)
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
  refine (index_set frame site.cover site.stack taken set stackGap saved regs room).mono
    fun s ⟨at_, joined, last, same, regs⟩ => ?_
  obtain ⟨entry, frame⟩ := new_entry site run work first valid slot joined last same
  exact ⟨at_, entry, frame, regs⟩

/-- The function returns the entry of the header `x`. The header belongs on top of the branch
`rest`. -/
theorem leads_addToBlockIndex
    (site : IndexSite p lib H M b n ks name t key x rest best cell r m) :
    Leads p lib ⟨coreRV64AddToBlockIndexBase, r, m⟩
      (Handed H ⟨coreRV64AddToBlockIndexBase, r, m⟩ (indexRanges M b n ks t r) fun q out =>
        (∃ y ∈ ks, name y = x.hash ∧ q 10 = y + 40#64 ∧ Frozen p m out ∧
          Changes [(r 2 - 5088#64, 5088)] m out) ∨
        x.hash ∉ ks.map name ∧ ∃ z c n' ks' gone, q 10 = z + 40#64 ∧
          NewEntry p H M b n ks name t key x rest best (r 12) m z c n' ks' gone
            (wroteParts M b n ks t r) (units (8 * (4 * ks.length + 32)) + 2) out) := by
  have link := site.link
  have found := index_lookup site
  refine found.bind fun ⟨pc, u, heap⟩ ⟨frame, _, same, changes, u2, u20, kept, which⟩ => ?_
  dsimp only at frame same changes u2 u20 kept which
  rcases which with ⟨rfl, y, mem, named, u21⟩ | ⟨rfl, new, regs, u25, u22, u23, spelled⟩
  · refine index_exit link site.stack frame u2 u20 kept ?_ fun q q10 => .inl ⟨y, mem, named,
      q10.trans u21, same, changes⟩
    exact (Heap.Keeps.changes changes (List.forall_mem_singleton.mpr site.stackTaken)).parts
      (List.forall_mem_singleton.mpr ⟨_, .head _, .refl⟩)
  refine (index_node site frame same changes regs u25 u22 u23 spelled).bind fun ⟨_, u, heap⟩
    ⟨at_, z, node, regs, u1, u10, u11, u12, u13, u14⟩ => ?_
  obtain rfl := at_
  refine (index_insert site new node regs u1 u10 u11 u12 u13 u14).bind fun ⟨_, u, heap⟩
    ⟨at_, c, n', ks', gone, added, regs, u10⟩ => ?_
  obtain rfl := at_
  refine (index_find site new added regs u10).bind fun ⟨_, u, heap⟩ ⟨at_, run, fields, named,
    previous, skip, height, status, saved, regs, parent⟩ => ?_
  obtain rfl := at_
  refine (index_link site run fields named previous skip height status saved regs parent).bind
    fun ⟨_, u, heap⟩ ⟨at_, run, status, regs⟩ => ?_
  obtain rfl := at_
  refine (index_total site new run status regs).bind fun ⟨_, u, heap⟩ ⟨at_, run, status, regs, u9,
    below⟩ => ?_
  obtain rfl := at_
  refine (index_sum site run status regs u9 below).bind fun ⟨_, u, heap⟩ ⟨at_, run, status, regs,
    u10, work⟩ => ?_
  obtain rfl := at_
  refine (index_last site run status regs u10 work).bind fun ⟨_, u, heap⟩ ⟨at_, entry, frame,
    u2, u20, u21, kept⟩ => ?_
  obtain rfl := at_
  refine index_exit link site.stack frame u2 u20 kept (entry.since.keeps.parts fun q mem => ?_)
    fun q q10 => .inr ⟨new, z, c, n', ks', gone, q10.trans u21, entry⟩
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

end BtcLean.Impl.ISA.RV64.Chain
