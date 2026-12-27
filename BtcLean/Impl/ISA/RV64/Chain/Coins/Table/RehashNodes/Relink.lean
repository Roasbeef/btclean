import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.RehashNodes.Relinking

/-!
# The loop that moves the entries of a coin cache to a new array on RV64

Checked claims:

* `leads_relink`: after the loop all entries are in the new table.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {v b cell a : Word}
  {s : CacheShape} {n : Nat} {name : Word → OutPoint} {r u w : Nat → Word} {m heap out : Memory}
  {done todo xs : List Entry} {x e : Entry}

/-- The next entry or the end of the loop. -/
private abbrev RelinkOnward (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell v : Word)
    (s : CacheShape) (b : Word) (n : Nat) (name : Word → OutPoint) (r : Nat → Word) (m : Memory)
    (todo : List Entry) (t : State) : Prop :=
  t.pc = (if todo = [] then coreRV64RehashNodesBase + 128#64
    else coreRV64RehashNodesBase + 78#64) ∧
  t.regs 9 = (todo.map Entry.node).headD 0#64 ∧
  ∃ done, Relinking p lib H cell v s b n name r m done todo t.regs t.mem

/-- The branch at the end of the loop looks at the address of the next entry. -/
theorem relink_onward (live : ∀ e ∈ todo, e.node ≠ 0#64) :
    (if (todo.map Entry.node).headD 0#64 = 0#64 then coreRV64RehashNodesBase + 128#64
      else coreRV64RehashNodesBase + 78#64) =
    if todo = [] then coreRV64RehashNodesBase + 128#64
      else coreRV64RehashNodesBase + 78#64 := by
  cases todo with
  | nil => rfl
  | cons y todo =>
    exact (ite_eq_right (live y (.head _))).trans (ite_eq_right (List.cons_ne_nil _ _)).symm

/-- The remainder that selects a bucket. -/
theorem relinkSlot_word (some : 0 < n) (few : n ≤ 2 ^ 25) :
    remainder false (outPointHash s.k0 s.k1 (name a)) (BitVec.ofNat 64 n) =
      BitVec.ofNat 64 (slotIn s n name a) := by
  have lt : slotIn s n name a < n := Nat.mod_lt _ some
  have nonzero : ¬BitVec.ofNat 64 n = 0 := fun zero =>
    absurd (ofNat_zero (by omega) zero) (by omega)
  rw [remainder, ite_eq_right nonzero, ite_eq_right Bool.false_ne_true]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.umod_eq, BitVec.toNat_umod, toNat_small (by omega), toNat_small (by omega), slotIn]

set_option maxRecDepth 65536 in
/-- The function loads the word of the bucket of the entry `x`. -/
private theorem relink_look (site : CacheRehashSite p lib H v s n cell r m)
    (named : ∀ e ∈ s.entries, name e.node = e.key)
    (now : Relinking p lib H cell v s b n name r m done (x :: xs) u heap)
    (first : u 9 = x.node) :
    Leads p lib ⟨coreRV64RehashNodesBase + 78#64, u, heap⟩
      (Reached (coreRV64RehashNodesBase + 116#64) fun w out =>
        Relinking p lib H cell v s b n name r m done (x :: xs) w out ∧ w 8 = x.node ∧
          w 9 = (xs.map Entry.node).headD 0#64 ∧
          w 10 = BitVec.ofNat 64 (slotIn s n name x.node) ∧
          w 15 = b + BitVec.ofNat 64 (8 * slotIn s n name x.node) ∧
          w 14 = bucketWord out b (slotIn s n name x.node)) := by
  have stack := site.stack
  have zone := now.zone site
  have mem : x ∈ s.entries := now.perm.mem_iff.mp (by simp)
  have entry := site.cache.entries x mem
  have own := entry.own
  have key := now.key site mem
  have away := site.cache.node_off mem site.off
  have object := site.cache.object
  have table : Copy m heap (v + 368#64) (v + 368#64) 16 := now.words site (o := 368) (by omega)
  have k0 : readLE heap (v + 368#64) 8 = s.k0 := (read_copied (copy_head table (by omega))).trans
    site.cache.k0
  have k1 : readLE heap (v + 376#64) 8 = s.k1 := by
    have := read_copied (copy_slice table (o := 8) (k := 8) (by omega))
    rw [BitVec.add_assoc] at this
    exact this.trans site.cache.k1
  have objectOff := site.off _ (.head _)
  have next : readLE heap x.node 8 = (xs.map Entry.node).headD 0#64 := by
    have chain := now.links x xs rfl
    cases xs with
    | nil => exact chain
    | cons y ys => exact chain.1
  have lt : slotIn s n name x.node < n := Nat.mod_lt _ zone.some
  have place := zone.place lt
  have index := shift_three (slotIn s n name x.node)
  have sum : BitVec.ofNat 64 (8 * slotIn s n name x.node) + b =
      b + BitVec.ofNat 64 (8 * slotIn s n name x.node) := BitVec.add_comm ..
  have rem := relinkSlot_word (s := s) (name := name) (a := x.node) zone.some site.few
  rw [named x mem] at rem
  have start := fun _ : Unit => now
  obtain ⟨⟨setting, u2, kept, saved, sg, since⟩, holds, perm, row, links, last, u18, u19, u20, u22,
    u23, u24⟩ := now
  clear row links last holds saved table
  obtain ⟨-, -, -, guard, guardFixed, keep, -⟩ := id setting.host
  have code' := setting.code .rehashNodes
  rv_run code'
  rv_call (leads_keyHash (o := x.key) setting) with q out changes answer
  rename_i still top
  have changes' : Changes [(r 2 - 192#64, 96)] heap out := by rv_fact
  have later := (start ()).called (w := q) site changes' (by rv_fact) (by rv_keeps)
  have q8 : q 8 = x.node := by rv_fact
  have q9 : q 9 = (xs.map Entry.node).headD 0#64 := by rv_fact
  have setting := later.frame.setting
  have q19 := later.u19
  have q20 := later.u20
  replace later := fun _ : Unit => later
  have code' := setting.code .rehashNodes
  clear changes changes'
  rv_run code' 108
  rw [rem]
  rv_run code' 114
  rw [index, sum]
  rv_run code' 116
  refine reached ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (later ()).called site .refl (by rv_fact) (by rv_keeps)
  all_goals rv_fact

set_option maxRecDepth 65536 in
/-- The bucket of the entry has other entries. The entry becomes the first one of the bucket. -/
private theorem relink_used (site : CacheRehashSite p lib H v s n cell r m)
    (now : Relinking p lib H cell v s b n name r m done (x :: xs) u heap)
    (word : bucketWord heap b (slotIn s n name x.node) = a) (used : a ≠ 0#64)
    (u8 : u 8 = x.node) (u9 : u 9 = (xs.map Entry.node).headD 0#64) (u14 : u 14 = a)
    (u15 : u 15 = b + BitVec.ofNat 64 (8 * slotIn s n name x.node)) :
    Leads p lib ⟨coreRV64RehashNodesBase + 118#64, u, heap⟩
      (RelinkOnward p lib H cell v s b n name r m xs) := by
  have near := now.near site
  have lt : slotIn s n name x.node < n := Nat.mod_lt _ near.some
  have old := word ▸ now.row.word_mem (word.trans_ne used) lt
  have at_ : a ∈ (v + 408#64) :: x.node :: done.map Entry.node := by
    simp only [List.mem_cons] at old ⊢
    tauto
  have other : a ≠ x.node := fun eq => by
    have once := near.once
    rw [List.nodup_cons, List.nodup_cons] at once
    rcases List.mem_cons.mp old with same | mem
    · exact once.1 (by simp [← same, eq])
    · exact once.2.1 (eq ▸ mem)
  have offAX := near.two at_ (.tail _ (.head _)) other
  have place := near.place lt
  have ownA := near.own a at_
  have ownX := near.own x.node (by simp)
  have offX := near.away (y := x.node) (by simp) lt
  have offA := near.away at_ lt
  have live : ∀ e ∈ xs, e.node ≠ 0#64 := fun e mem => (now.zone site).live _ (.tail _
    (List.mem_map_of_mem (now.perm.mem_iff.mp (by simp [mem]))))
  have goes := relink_onward live
  simp only [bucketWord] at word
  have code' := now.frame.setting.code .rehashNodes
  rv_run code' 128 78
  refine leads_pause (known := fun out => Changes [(x.node, 8), (a, 8)] heap out ∧
    readLE out x.node 8 = readLE heap a 8 ∧ readLE out a 8 = x.node) ?_ ?_
  · refine ⟨?_, ?_, ?_⟩ <;> rv_fact
  rintro out ⟨changes, link, first⟩
  refine .done ⟨goes, by rv_fact, now.joined site word used changes link first (by rv_fact) ?_⟩
  rv_keeps

set_option maxRecDepth 65536 in
/-- The bucket of the entry is empty. The entry becomes the first one of the list. -/
private theorem relink_empty (site : CacheRehashSite p lib H v s n cell r m)
    (now : Relinking p lib H cell v s b n name r m done (x :: xs) u heap)
    (empty : bucketWord heap b (slotIn s n name x.node) = 0#64)
    (u8 : u 8 = x.node) (u9 : u 9 = (xs.map Entry.node).headD 0#64)
    (u10 : u 10 = BitVec.ofNat 64 (slotIn s n name x.node))
    (u15 : u 15 = b + BitVec.ofNat 64 (8 * slotIn s n name x.node)) :
    Leads p lib ⟨coreRV64RehashNodesBase + 218#64, u, heap⟩
      (RelinkOnward p lib H cell v s b n name r m xs) := by
  have near := now.near site
  have lt (y : Word) : slotIn s n name y < n := Nat.mod_lt _ near.some
  have memL : v + 408#64 ∈ (v + 408#64) :: x.node :: done.map Entry.node := .head _
  have memX : x.node ∈ (v + 408#64) :: x.node :: done.map Entry.node := .tail _ (.head _)
  have place := near.place (lt x.node)
  have ownX := near.own _ memX
  have ownL := near.own _ memL
  have offX := near.away memX (lt x.node)
  have offL := near.away memL (lt x.node)
  have offLX := near.two memL memX fun eq => (List.nodup_cons.mp near.once).1 (eq ▸ .head _)
  have live : ∀ e ∈ xs, e.node ≠ 0#64 := fun e mem => (now.zone site).live _ (.tail _
    (List.mem_map_of_mem (now.perm.mem_iff.mp (by simp [mem]))))
  have goes := relink_onward live
  have u18 := now.u18
  have u22 := now.u22
  have head := now.row.chain
  have code' := now.frame.setting.code .rehashNodes
  cases done with
  | nil =>
    have head : readLE heap (v + 408#64) 8 = 0#64 := head
    rv_run code' 128 78
    rv_run code' 128 78
    refine leads_pause (known := fun out => Changes (placeCells (v + 408#64) b x.node
      (slotIn s n name) []) heap out ∧ readLE out x.node 8 = readLE heap (v + 408#64) 8 ∧
      readLE out (v + 408#64) 8 = x.node ∧
      bucketWord out b (slotIn s n name x.node) = v + 408#64) ?_ ?_
    · refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [placeCells, bucketCell, List.head?_nil, Option.toList_none, List.map_nil]
        rv_fact
      · rv_fact
      · rv_fact
      · simp only [bucketWord]
        rw [read_eight]
    rintro out ⟨changes, link, first, here⟩
    refine .done ⟨goes, by rv_fact, now.placed site empty changes link first here (by simp)
      (by rv_fact) (by rv_fact) ?_⟩
    simp only
    rv_keeps
  | cons y ys =>
    have memY : y.node ∈ (v + 408#64) :: x.node :: (y :: ys).map Entry.node := by simp
    have head : readLE heap (v + 408#64) 8 = y.node := head.1
    have some := near.live _ memY
    have place2 := near.place (lt y.node)
    have index := shift_three (slotIn s n name y.node)
    have sum : BitVec.ofNat 64 (8 * slotIn s n name y.node) + b =
        b + BitVec.ofNat 64 (8 * slotIn s n name y.node) := BitVec.add_comm ..
    have u21 := now.last y rfl
    have u19 := now.u19
    have lead := now.row.leader (a := y.node) rfl
    have differ : slotIn s n name y.node ≠ slotIn s n name x.node := fun eq =>
      near.live _ memL (lead.symm.trans ((congrArg _ eq).trans empty))
    have gap := near.between differ (lt _) (lt _)
    have offX2 := near.away memX (lt y.node)
    have offL2 := near.away memL (lt y.node)
    rv_run code' 128 78
    refine leads_branch (fun no => absurd no some) fun _ => ?_
    rv_run code' 240
    rw [index, sum]
    rv_run code' 128 78
    refine leads_pause (known := fun out => Changes (placeCells (v + 408#64) b x.node
      (slotIn s n name) ((y :: ys).map Entry.node)) heap out ∧
      readLE out x.node 8 = readLE heap (v + 408#64) 8 ∧ readLE out (v + 408#64) 8 = x.node ∧
      bucketWord out b (slotIn s n name x.node) = v + 408#64 ∧
      bucketWord out b (slotIn s n name y.node) = x.node) ?_ ?_
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simp only [placeCells, bucketCell, List.map_cons, List.head?_cons, Option.toList_some,
          List.map_nil]
        rv_fact
      · rv_fact
      · rv_fact
      · simp only [bucketWord]
        rv_fact
        simp only [BitVec.ushiftRight_zero, BitVec.setWidth_eq]
      · simp only [bucketWord]
        rw [read_eight]
    rintro out ⟨changes, link, first, here, top⟩
    refine .done ⟨goes, by rv_fact, now.placed site empty changes link first here
      (by simpa using top) (by rv_fact) (by rv_fact) ?_⟩
    simp only
    rv_keeps

/-- The loop puts the entries `todo` into the new table. -/
theorem leads_relink (site : CacheRehashSite p lib H v s n cell r m)
    (named : ∀ e ∈ s.entries, name e.node = e.key)
    (now : Relinking p lib H cell v s b n name r m done todo u heap)
    (first : u 9 = (todo.map Entry.node).headD 0#64) :
    Leads p lib ⟨if todo = [] then coreRV64RehashNodesBase + 128#64
        else coreRV64RehashNodesBase + 78#64, u, heap⟩
      (Reached (coreRV64RehashNodesBase + 128#64) fun w out =>
        ∃ es, Relinking p lib H cell v s b n name r m es [] w out) := by
  induction todo generalizing done u heap with
  | nil => exact reached ⟨done, now⟩
  | cons x xs ih =>
    rw [ite_eq_right (List.cons_ne_nil _ _)]
    refine (relink_look site named now first).bind fun t hold => ?_
    obtain ⟨at_, now, w8, w9, w10, w15, w14⟩ := hold
    obtain ⟨_, w, out⟩ := t
    subst at_
    dsimp only at now w8 w9 w10 w15 w14
    have code' := now.frame.setting.code .rehashNodes
    refine Leads.bind (post := RelinkOnward p lib H cell v s b n name r m xs) ?_ fun t hold => ?_
    · rv_run code' 218 118
      refine leads_branch (fun empty => ?_) fun used => ?_
      · exact relink_empty site now empty w8 w9 w10 w15
      · exact relink_used site now rfl used w8 w9 w14 w15
    · obtain ⟨at_, w9, done', now⟩ := hold
      obtain ⟨_, w, out⟩ := t
      subst at_
      exact ih now w9

end BtcLean.Impl.ISA.RV64.Chain
