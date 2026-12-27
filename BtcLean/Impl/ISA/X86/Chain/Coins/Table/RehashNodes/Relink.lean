import BtcLean.Impl.ISA.RV64.WideFixed
import BtcLean.Impl.ISA.X86.Chain.Coins.OutPointHash
import BtcLean.Impl.ISA.X86.Chain.Coins.Table.RehashNodes.Relinking
import BtcLean.Impl.ISA.X86.Chain.Reached

/-!
# The loop that moves the entries of a coin cache to a new array on x86-64

Checked claims:

* `leads_relink`: after the loop all entries are in the new table.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Entry bucketCell bucketWord changes_copy changes_frozen
  changes_parts copy_head copy_slice outPointHash placeCells shift_three slotIn)
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {v b fs a : Word}
  {s : BtcLean.Impl.ISA.RV64.Chain.CacheShape} {n : Nat} {name : Word → OutPoint}
  {r u w : Nat → Word} {m heap out : Memory} {done todo xs : List Entry} {x e : Entry}
  {g : Flags}

/-- The next entry or the end of the loop. -/
private abbrev RelinkOnward (p : Permissions) (lib : Library) (H : Heap (UserData p)) (fs v : Word)
    (s : BtcLean.Impl.ISA.RV64.Chain.CacheShape) (b : Word) (n : Nat) (name : Word → OutPoint)
    (r : Nat → Word) (m : Memory) (todo : List Entry) (t : State) : Prop :=
  t.pc = (if todo = [] then coreAMD64RehashNodesBase + 162#64
    else coreAMD64RehashNodesBase + 102#64) ∧ t.fsBase = fs ∧
  t.regs 15 = (todo.map Entry.node).headD 0#64 ∧
  ∃ done, Relinking p lib H fs v s b n name r m done todo t.regs t.mem

/-- The branch at the end of the loop looks at the address of the next entry. -/
private theorem relink_onward (live : ∀ e ∈ todo, e.node ≠ 0#64) :
    (if (todo.map Entry.node).headD 0#64 = 0#64 then coreAMD64RehashNodesBase + 162#64
      else coreAMD64RehashNodesBase + 102#64) =
    if todo = [] then coreAMD64RehashNodesBase + 162#64
      else coreAMD64RehashNodesBase + 102#64 := by
  cases todo with
  | nil => rfl
  | cons y todo =>
    exact (ite_eq_right (live y (.head _))).trans (ite_eq_right (List.cons_ne_nil _ _)).symm

set_option maxRecDepth 65536 in
/-- The function hashes the outpoint of the entry `x` and loads the word of its bucket. -/
private theorem relink_look (site : CacheRehashSite p lib H v s n fs r m)
    (named : ∀ e ∈ s.entries, name e.node = e.key)
    (now : Relinking p lib H fs v s b n name r m done (x :: xs) u heap)
    (first : u 15 = x.node) :
    Leads p lib ⟨coreAMD64RehashNodesBase + 102#64, u, g, heap, fs⟩
      (Reached (coreAMD64RehashNodesBase + 140#64) fs fun w out =>
        Relinking p lib H fs v s b n name r m done (x :: xs) w out ∧ w 14 = x.node ∧
          w 15 = (xs.map Entry.node).headD 0#64 ∧
          w 2 = BitVec.ofNat 64 (slotIn s n name x.node) ∧
          w 0 = b + BitVec.ofNat 64 (8 * slotIn s n name x.node) ∧
          w 1 = bucketWord out b (slotIn s n name x.node)) := by
  have stack := site.stack
  have zone := now.zone site
  have mem : x ∈ s.entries := now.perm.mem_iff.mp (by simp)
  have entry := site.cache.entries x mem
  have own : Owned (reads p) (writes p) 8 (x.node, 120) := entry.own
  have key := now.key site mem
  have away := site.cache.node_off mem site.off
  have object : Owned (reads p) (writes p) 8 (v, 456) := site.cache.object
  have table : Copy m heap (v + 368#64) (v + 368#64) 16 := now.words site (o := 368) (by omega)
  have k0 : readLE heap (v + 368#64) 8 = s.k0 := (read_copied (copy_head table (by omega))).trans
    site.cache.k0
  have k1 : readLE heap (v + 376#64) 8 = s.k1 := by
    have := read_copied (copy_slice table (o := 8) (k := 8) (by omega))
    rw [BitVec.add_assoc] at this
    exact this.trans site.cache.k1
  have next : readLE heap x.node 8 = (xs.map Entry.node).headD 0#64 := by
    have chain := now.links x xs rfl
    cases xs with
    | nil => exact chain
    | cons y ys => exact chain.1
  have lt : slotIn s n name x.node < n := Nat.mod_lt _ zone.some
  have start := fun _ : Unit => now
  obtain ⟨⟨setting, u3, u4, df, back, s15, s14, s13, s12, s5, s3, sg, head, single, since⟩,
    holds, perm, row, links, last, u5, u12⟩ := now
  clear row links last holds table
  have host := setting.host
  have code := setting.code
  have code' := code .rehashNodes
  x_run code' 140
  have push : Changes [(r 4 - 96#64, 8)] heap
      (storeLE 8 heap (r 4 + 18446744073709551520#64) 6957216#64) := by region
  have pushStill : Frozen (user p) heap
      (storeLE 8 heap (r 4 + 18446744073709551520#64) 6957216#64) :=
    changes_frozen (p := user p) push (by simpa using by region)
  have key1 := key.copied (p := user p) (changes_copy push (List.forall_mem_singleton.mpr
    ((away.mono (show Part (r 4 - 96#64, 8) (r 4 - 4248#64, 4256) by region)).mono_right
      (show Part (x.node + 8#64, 36) (x.node, 120) by region))))
  refine leads_after (leads_outPointHash (o := x.key) host code
    ⟨?link, ?df, ?stack, ?top, ?txid, ?bytes, ?vout, ?apart⟩) host.keep
    fun q g1 out top1 kept df1 changes1 answer _ => ?back
  case link => x_side
  case df => x_fact
  case stack => simp only [↓readPut, subLiteral]; region
  case top => simp only [↓readPut]; region
  case txid => simp only [↓readPut]; region
  case bytes => simp only [↓readPut]; exact key1.txid
  case vout =>
    have wide := key.vout
    rw [BitVec.add_assoc] at wide
    simp only [↓readPut]
    rw [show x.node + 40#64 = x.node + (8#64 + 32#64) from rfl, wide]
    exact narrow_wide _
  case apart =>
    have gap := (away.mono (show Part (r 4 - 120#64, 24) (r 4 - 4248#64, 4256) by
      region)).mono_right (show Part (x.node + 8#64, 32) (x.node, 120) by region)
    simp only [↓readPut, subLiteral]
    region
  try simp only [↓readPut, addLiterals, subLiteral, BitVec.add_assoc] at top1 changes1 answer
  simp only [↓readPut, readMemory]
  rw [show r 4 + 18446744073709551496#64 = r 4 - 120#64 by bv_omega] at changes1
  have total : Changes [(r 4 - 120#64, 32)] heap out :=
    (show Changes [(r 4 - 120#64, 32)] heap
      (storeLE 8 heap (r 4 + 18446744073709551520#64) 6957216#64) by region).trans
      (changes_parts changes1 (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq, exists_eq_left]
        region))
  have kept' : RV64.Wide.Keeps relinkSaved q u := by
    intro i mem
    simp only [relinkSaved, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl
    · x_fact
    · rw [top1, u4]
      bv_omega
    all_goals x_fact
  have later := (start ()).called site total kept' df1
  have q14 : q 14 = x.node := by x_fact
  have q15 : q 15 = (xs.map Entry.node).headD 0#64 := by x_fact
  have q5 := later.u5
  have q12 := later.u12
  have setting' := later.frame.setting
  replace later := fun _ : Unit => later
  have code' := setting'.code .rehashNodes
  have place : Owned (reads p) (writes p) 8
      (b + BitVec.ofNat 64 (8 * slotIn s n name x.node), 8) := zone.place lt
  have nonzero : ¬BitVec.ofNat 64 n = 0#64 := fun zero => by
    have := congrArg BitVec.toNat zero
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show n < 2 ^ 64 by have := site.few; omega)] at this
    exact Nat.ne_of_gt zone.some this
  have rem : outPointHash s.k0 s.k1 x.key % BitVec.ofNat 64 n =
      BitVec.ofNat 64 (slotIn s n name x.node) := by
    have bound := site.few
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_umod, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show slotIn s n name x.node < 2 ^ 64 by omega), slotIn, named x mem]
  x_run code' 137
  rw [rem, shift_three]
  x_run code' 140
  refine reached ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (later ()).called site .refl (by x_keeps) (by have := (later ()).frame.df; x_fact)
  all_goals x_fact

set_option maxRecDepth 65536 in
/-- The bucket of the entry has other entries. The entry becomes the first one of the bucket. -/
private theorem relink_used (site : CacheRehashSite p lib H v s n fs r m)
    (now : Relinking p lib H fs v s b n name r m done (x :: xs) u heap)
    (word : bucketWord heap b (slotIn s n name x.node) = a) (used : a ≠ 0#64)
    (u0 : u 0 = b + BitVec.ofNat 64 (8 * slotIn s n name x.node)) (u1 : u 1 = a)
    (u14 : u 14 = x.node) (u15 : u 15 = (xs.map Entry.node).headD 0#64) :
    Leads p lib ⟨coreAMD64RehashNodesBase + 145#64, u, g, heap, fs⟩
      (RelinkOnward p lib H fs v s b n name r m xs) := by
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
  have place : Owned (reads p) (writes p) 8
      (b + BitVec.ofNat 64 (8 * slotIn s n name x.node), 8) := near.place lt
  have ownA : Owned (reads p) (writes p) 8 (a, 8) := near.own a at_
  have ownX : Owned (reads p) (writes p) 8 (x.node, 8) := near.own x.node (by simp)
  have offX := near.away (y := x.node) (by simp) lt
  have offA := near.away at_ lt
  have live : ∀ e ∈ xs, e.node ≠ 0#64 := fun e mem => (now.zone site).live _ (.tail _
    (List.mem_map_of_mem (now.perm.mem_iff.mp (by simp [mem]))))
  have goes := relink_onward live
  have word' := word
  simp only [bucketWord] at word'
  have code' := now.frame.setting.code .rehashNodes
  x_run code' 102 162
  refine leads_pause (known := fun out => Changes [(x.node, 8), (a, 8)] heap out ∧
    readLE out x.node 8 = readLE heap a 8 ∧ readLE out a 8 = x.node) ⟨?_, ?_, ?_⟩ ?_
  · region
  · x_fact
  · x_fact
  rintro out ⟨changes, link, first⟩
  exact .done ⟨goes, rfl, by x_fact, now.joined site word used changes link first (by x_keeps)
    (by have := now.frame.df; x_fact)⟩

set_option maxRecDepth 65536 in
/-- The bucket of the entry is empty. The entry becomes the first one of the list. -/
private theorem relink_empty (site : CacheRehashSite p lib H v s n fs r m)
    (now : Relinking p lib H fs v s b n name r m done (x :: xs) u heap)
    (empty : bucketWord heap b (slotIn s n name x.node) = 0#64)
    (u0 : u 0 = b + BitVec.ofNat 64 (8 * slotIn s n name x.node))
    (u2 : u 2 = BitVec.ofNat 64 (slotIn s n name x.node))
    (u14 : u 14 = x.node) (u15 : u 15 = (xs.map Entry.node).headD 0#64) :
    Leads p lib ⟨coreAMD64RehashNodesBase + 272#64, u, g, heap, fs⟩
      (RelinkOnward p lib H fs v s b n name r m xs) := by
  have near := now.near site
  have lt (y : Word) : slotIn s n name y < n := Nat.mod_lt _ near.some
  have memL : v + 408#64 ∈ (v + 408#64) :: x.node :: done.map Entry.node := .head _
  have memX : x.node ∈ (v + 408#64) :: x.node :: done.map Entry.node := .tail _ (.head _)
  have place : Owned (reads p) (writes p) 8
      (b + BitVec.ofNat 64 (8 * slotIn s n name x.node), 8) := near.place (lt x.node)
  have ownX : Owned (reads p) (writes p) 8 (x.node, 8) := near.own _ memX
  have ownL : Owned (reads p) (writes p) 8 (v + 408#64, 8) := near.own _ memL
  have offX := near.away memX (lt x.node)
  have offL := near.away memL (lt x.node)
  have offLX := near.two memL memX fun eq => (List.nodup_cons.mp near.once).1 (eq ▸ .head _)
  have live : ∀ e ∈ xs, e.node ≠ 0#64 := fun e mem => (now.zone site).live _ (.tail _
    (List.mem_map_of_mem (now.perm.mem_iff.mp (by simp [mem]))))
  have goes := relink_onward live
  have u3 := now.frame.u3
  have u4 := now.frame.u4
  have u12 := now.u12
  have keep : readLE heap (r 4 - 88#64) 8 = v + 408#64 := now.frame.head
  have stack := site.stack
  have code' := now.frame.setting.code .rehashNodes
  have empty' := empty
  simp only [bucketWord] at empty'
  cases done with
  | nil =>
    have head : readLE heap (v + 408#64) 8 = 0#64 := now.row.chain
    x_run code' 102 162
    x_run code' 102 162
    refine leads_pause (known := fun out => Changes (placeCells (v + 408#64) b x.node
      (slotIn s n name) []) heap out ∧ readLE out x.node 8 = readLE heap (v + 408#64) 8 ∧
      readLE out (v + 408#64) 8 = x.node ∧
      bucketWord out b (slotIn s n name x.node) = v + 408#64) ⟨?_, ?_, ?_, ?_⟩ ?_
    · simp only [placeCells, bucketCell, List.head?_nil, Option.toList_none, List.map_nil]
      region
    · x_fact
    · x_fact
    · simp only [bucketWord]
      x_fact
      simp only [BitVec.setWidth_eq, BitVec.ushiftRight_zero]
    rintro out ⟨changes, link, first, here⟩
    refine .done ⟨goes, rfl, by x_fact, ?_⟩
    dsimp only
    exact now.placed site empty changes link first here (by simp) (by x_fact) (by x_keeps)
      (by have := now.frame.df; x_fact)
  | cons y ys =>
    have memY : y.node ∈ (v + 408#64) :: x.node :: (y :: ys).map Entry.node := by simp
    have head : readLE heap (v + 408#64) 8 = y.node := (now.row.chain).1
    have some := near.live _ memY
    have place2 : Owned (reads p) (writes p) 8
        (b + BitVec.ofNat 64 (8 * slotIn s n name y.node), 8) := near.place (lt y.node)
    have u13 := now.last y rfl
    have lead := now.row.leader (a := y.node) rfl
    have differ : slotIn s n name y.node ≠ slotIn s n name x.node := fun eq =>
      near.live _ memL (lead.symm.trans ((congrArg _ eq).trans empty))
    have gap := near.between differ (lt _) (lt _)
    have offX2 := near.away memX (lt y.node)
    have offL2 := near.away memL (lt y.node)
    x_run code' 296
    rw [ite_eq_right some]
    x_run code' 300
    x_run code' 102 162
    rw [shift_three]
    refine leads_pause (known := fun out => Changes (placeCells (v + 408#64) b x.node
      (slotIn s n name) ((y :: ys).map Entry.node)) heap out ∧
      readLE out x.node 8 = readLE heap (v + 408#64) 8 ∧ readLE out (v + 408#64) 8 = x.node ∧
      bucketWord out b (slotIn s n name x.node) = v + 408#64 ∧
      bucketWord out b (slotIn s n name y.node) = x.node) ⟨?_, ?_, ?_, ?_, ?_⟩ ?_
    · simp only [placeCells, bucketCell, List.map_cons, List.head?_cons, Option.toList_some,
        List.map_nil]
      region
    · x_fact
    · x_fact
    · simp only [bucketWord]
      x_fact
      simp only [BitVec.setWidth_eq, BitVec.ushiftRight_zero]
    · simp only [bucketWord]
      x_fact
      simp only [BitVec.setWidth_eq, BitVec.ushiftRight_zero]
    rintro out ⟨changes, link, first, here, top⟩
    refine .done ⟨goes, rfl, by x_fact, ?_⟩
    dsimp only
    exact now.placed site empty changes link first here (by simpa using top) (by x_fact)
      (by x_keeps) (by have := now.frame.df; x_fact)

/-- The loop puts the entries `todo` into the new table. -/
theorem leads_relink (site : CacheRehashSite p lib H v s n fs r m)
    (named : ∀ e ∈ s.entries, name e.node = e.key)
    (now : Relinking p lib H fs v s b n name r m done todo u heap)
    (first : u 15 = (todo.map Entry.node).headD 0#64) :
    Leads p lib ⟨if todo = [] then coreAMD64RehashNodesBase + 162#64
        else coreAMD64RehashNodesBase + 102#64, u, g, heap, fs⟩
      (Reached (coreAMD64RehashNodesBase + 162#64) fs fun w out =>
        ∃ es, Relinking p lib H fs v s b n name r m es [] w out) := by
  induction todo generalizing done u g heap with
  | nil => exact reached ⟨done, now⟩
  | cons x xs ih =>
    rw [ite_eq_right (List.cons_ne_nil _ _)]
    refine from_there (relink_look site named now first) fun w g' out hold => ?_
    obtain ⟨now, w14, w15, w2, w0, w1⟩ := hold
    have code' := now.frame.setting.code .rehashNodes
    refine Leads.bind (post := RelinkOnward p lib H fs v s b n name r m xs) ?_ fun t hold => ?_
    · x_run code' 272 145
      refine leads_branch (fun empty => ?_) fun used => ?_
      · exact relink_empty site now empty w0 w2 w14 w15
      · exact relink_used site now rfl used w0 w1 w14 w15
    · obtain ⟨at_, fsb, w15, done', now⟩ := hold
      obtain ⟨_, w, g', out, _⟩ := t
      subst at_ fsb
      exact ih now w15

end BtcLean.Impl.ISA.X86.Chain
