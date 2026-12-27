import BtcLean.Impl.ISA.RV64.Chain.HeaderMove
import BtcLean.Impl.ISA.RV64.Chain.HeaderTable.GrowFrame
import BtcLean.Impl.ISA.RV64.Chain.HeaderTable.RehashSite
import BtcLean.Impl.ISA.RV64.Chain.SetGrow
import BtcLean.Impl.ISA.RV64.Chain.SinceAfter

/-!
  # The function that enlarges the table of all headers in Core on RV64

  Checked claims:
  * `leads_headerRehash`: the table then has the requested number of buckets and
    the same nodes.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data heapLibrary)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {h b c cell : Word} {n n' : Nat}
  {ks ks' : List Word} {name : Word → Hash256} {m heap : Memory} {r u v : Nat → Word}

set_option maxRecDepth 65536 in
/-- The new array is a new block with zeros. -/
private theorem rehash_start (site : RehashSite p lib H h b n ks name n' cell r m) :
    Leads p lib ⟨coreRV64HeaderRehashBase, r, m⟩ (Reached (coreRV64HeaderRehashBase + 76#64)
      fun u heap => ∃ c, GrowFrame p lib cell r heap ∧ Frozen p m heap ∧
        Since H [] [(r 2 - 4160#64, 4160)] (units (8 * n')) m heap ∧
        Unused H m (c, 8 * n') ∧ Owned p.readable p.writable 16 (c, 8 * n') ∧
        H.block heap c (8 * n') ∧ Zeros heap c (8 * n') ∧ u 2 = r 2 - 64#64 ∧ u 8 = h ∧
        u 9 = BitVec.ofNat 64 n' ∧ u 18 = c ∧ u 19 = cell ∧
        Keeps [3, 4, 21, 22, 23, 24, 25, 26, 27] u r) := by
  obtain ⟨host, code, heaps, bytes, link, stack, stackTaken, table, gap, r10, r11, many, dense,
    room⟩ := site
  have few : n' ≤ 2 ^ 25 := by
    have := table.small
    omega
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, _, null⟩ := host
  have code' := code .headerRehash
  have size := shift_three n'
  have count : (BitVec.ofNat 64 n').toNat = n' := toNat_small (by omega)
  have wide : 8 * n' < 2 ^ 64 := by omega
  rv_run code' 76
  refine leads_branch (fun yes => ?_) fun _ => ?_
  · have := congrArg BitVec.toNat yes
    rw [count] at this
    exact absurd this (by simp; omega)
  rv_run code' 76
  rw [count]
  refine leads_branch (fun yes => absurd yes (by simp; omega)) fun _ => ?_
  rv_run code' 58
  rw [size]
  refine leads_pause (known := fun heap => GrowFrame p lib cell r heap ∧
    Changes [(r 2 - 4160#64, 4160)] m heap) ⟨?_, by region⟩ ?_
  · constructor <;> rv_fact
  rintro mid ⟨frame, old⟩
  have same := changes_frozen (p := p) old (by simpa using stack.write)
  have first : Since H [] [(r 2 - 4160#64, 4160)] 0 m mid :=
    .changes old (by simpa using stackTaken)
  have code := frame.code
  have code' := code .headerRehash
  have host := frame.host
  rv_run code' 76
  have pos : 0 < 8 * n' := by omega
  have small : 8 * n' ≤ largeLimit := by unfold largeLimit; omega
  have room := first.left (d := units (8 * n')) (by simpa using room)
  rv_heap (leads_new (n := 8 * n') heaps) with q heap same1 keeps grant
  have grant : H.Grant [(r 2 + 18446744073709551552#64 - 4096#64, 4096)] mid heap (8 * n')
    (q 10) := grant
  rw [show r 2 + 18446744073709551552#64 - 4096#64 = r 2 - 4160#64 by bv_omega] at grant
  obtain ⟨c, q10⟩ : ∃ c, q 10 = c := ⟨_, rfl⟩
  rw [q10] at grant
  have low : Part (r 2 - 4160#64, 4096) (r 2 - 4160#64, 4160) := by region
  have own := granted_own (p := p) grant
  have second := first.trans (.grant grant) (by simp) fun q mem =>
    .inl ⟨_, .head _, List.mem_singleton.mp mem ▸ low⟩
  have fresh := (unused_grant grant).since first
  have high : Part (r 2 - 64#64, 64) (r 2 - 4160#64, 4160) := by region
  have gapC := fresh.apart stackTaken
  have frame := frame.copied same1 ((Since.grant grant).copy
    (first.owned (taken_part stackTaken high)) fun q mem => by
      rw [List.mem_singleton.mp mem]
      region)
  have code := frame.code
  have code' := code .headerRehash
  have host := frame.host
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, _, null⟩ := host
  rv_run code' 76
  rv_call (leads_clear (n := 8 * n') (be := 16) bytes) with q1 out changes ⟨_, zeros⟩
  rw [show r 2 + 18446744073709551552#64 - 4096#64 = r 2 - 4160#64 by bv_omega] at changes
  have same2 := changes_frozen (p := p) changes (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨own.write, by region⟩)
  have clear : Since H [] [(c, 8 * n'), (r 2 - 4160#64, 4096)] 0 heap out := .changes changes (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨H.inside _ _ _ grant.live, second.owned (taken_part stackTaken low)⟩)
  have third := second.trans clear (by simp) fun q mem => by
    rcases (by simpa using mem : _ ∨ _) with rfl | rfl
    · exact .inr fresh
    · exact .inl ⟨_, .head _, low⟩
  have still : Copy heap out (r 2 - 64#64) (r 2 - 64#64) 64 := by
    refine changes_copy changes ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨gapC.mono_right high, by region⟩
  have frame := frame.copied same2 still
  refine reached ⟨c, frame, (same.trans same1).trans same2,
    third.less (by omega), fresh, own,
    clear.blocks _ _ pos grant.nonzero grant.live (by simp), zeros, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals rv_fact

/-- A word of a cleared array is zero. -/
private theorem word_zero {k i : Nat} (zeros : Zeros heap c (8 * k)) (lt : i < k) :
    readLE heap (c + BitVec.ofNat 64 (8 * i)) 8 = 0#64 := by
  have zeros' : Zeros heap (c + BitVec.ofNat 64 (8 * i)) 8 := fun j less => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact zeros _ (by omega)
  exact read_zeros zeros' (BitVec.add_zero _).symm (BitVec.add_zero _).symm (by decide)

/-- What the loop may change. -/
private abbrev moves (h : Word) (ks : List Word) (r : Nat → Word) : List (Word × Nat) :=
  (r 2 - 4160#64, 4160) :: (h + 16#64, 8) :: ks.map fun x => (x, 8)

set_option maxRecDepth 65536 in
/-- All nodes are in the new array. -/
private theorem rehash_moved (site : RehashSite p lib H h b n ks name n' cell r m)
    (frame : GrowFrame p lib cell r heap) (same : Frozen p m heap)
    (since : Since H [] [(r 2 - 4160#64, 4160)] (units (8 * n')) m heap)
    (fresh : Unused H m (c, 8 * n')) (own : Owned p.readable p.writable 16 (c, 8 * n'))
    (live : H.block heap c (8 * n')) (zeros : Zeros heap c (8 * n')) (u2 : u 2 = r 2 - 64#64)
    (u8 : u 8 = h) (u9 : u 9 = BitVec.ofNat 64 n') (u18 : u 18 = c) (u19 : u 19 = cell)
    (kept : Keeps [3, 4, 21, 22, 23, 24, 25, 26, 27] u r) :
    Leads p lib ⟨coreRV64HeaderRehashBase + 76#64, u, heap⟩
      (Reached (coreRV64HeaderRehashBase + 130#64) fun v out => ∃ ks' : List Word, ks'.Perm ks ∧
        GrowFrame p lib cell r out ∧ Frozen p m out ∧
        Since H [] (moves h ks r) (units (8 * n')) m out ∧ H.block out c (8 * n') ∧
        RowAt out c (h + 16#64) n' (fun x => bucketOf n' (name x)) ks' ∧ v 2 = r 2 - 64#64 ∧
        v 6 = h + 48#64 ∧ v 8 = h ∧ v 9 = BitVec.ofNat 64 n' ∧ v 18 = c ∧ v 19 = cell ∧
        Keeps [3, 4, 21, 22, 23, 24, 25, 26, 27] v r) := by
  obtain ⟨_, _, heaps, bytes, link, stack, stackTaken, table, gap, r10, r11, many, dense,
    room⟩ := site
  have few : n' ≤ 2 ^ 25 := by
    have := table.small
    omega
  have host := frame.host
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, _, null⟩ := host
  have code' := frame.code .headerRehash
  have object := table.object
  have parts (q : Word × Nat) (mem : q ∈ tableParts h b n ks) : Apart (c, 8 * n') q :=
    fresh.apart (table.used q mem)
  have apart := table.replaced parts
  have offs (q : Word × Nat) (mem : q ∈ tableParts h b n ks) : Copy m heap q.1 q.1 q.2 :=
    since.copy (table.used q mem) fun s inside => List.mem_singleton.mp inside ▸ gap q mem
  have object' : Copy m heap h h 48 := offs (h, 48) (by simp [tableParts])
  have node (x : Word) (mem : x ∈ ks) : Copy m heap x x 200 :=
    offs (x, 200) (by simp [tableParts, mem])
  have chain := table.row.chain.copied (copy_slice (o := 16) object' (by decide))
    fun x mem => copy_head (node x mem) (by decide)
  have write : Changes [(h + 16#64, 8)] heap (storeLE 8 heap (h + 16#64) 0#64) := by region
  have same1 := changes_frozen (p := p) write (by simpa using by region)
  have gap' (q : Word × Nat) (mem : q ∈ tableParts h c n' ks) :
      Apart (r 2 - 4160#64, 4160) q := by
    simp only [tableParts, List.mem_cons] at mem
    rcases mem with rfl | rfl | mem
    · exact gap _ (.head _)
    · exact (fresh.apart stackTaken).symm
    · exact gap _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mem))
  have grow : GrowSite p h c n' ks name r (storeLE 8 heap (h + 16#64) 0#64) :=
    { code := frame.code.frozen same1
      null := null
      object := object
      array := ⟨⟨by have := own.aligned; omega, own.read⟩, own.write⟩
      some := by omega
      few := few
      nodes := fun x mem => (table.nodes x mem).frozen (same.trans same1)
      links := fun x mem => (table.nodes x mem).next
      apart := apart
      gap := gap' }
  have stop : (if readLE m (h + 16#64) 8 = 0#64 then coreRV64HeaderRehashBase + 130#64
      else coreRV64HeaderRehashBase + 94#64) =
      if ks = [] then coreRV64HeaderRehashBase + 130#64
        else coreRV64HeaderRehashBase + 94#64 := by
    cases ks with
    | nil => exact ite_eq_left (show readLE m (h + 16#64) 8 = 0#64 from table.row.chain)
    | cons x xs =>
      have next := (table.nodes x (.head _)).next
      have live := host.live (a := x) (by region)
      have first : readLE m (h + 16#64) 8 = x := table.row.chain.1
      rw [first]
      exact (ite_eq_right live).trans (ite_eq_right (List.cons_ne_nil _ _)).symm
  have offA : Apart (h + 16#64, 8) (c, 8 * n') :=
    ((parts (h, 48) (by simp [tableParts])).mono_right (by region)).symm
  have offX (x : Word) (mem : x ∈ ks) : Apart (h + 16#64, 8) (x, 200) := by
    have := List.pairwise_cons.mp table.apart
    exact (this.1 (x, 200) (by simp [mem])).mono (by region)
  rv_run code' 94 130
  have begun : Rehashing p h c n' ks name r (storeLE 8 heap (h + 16#64) 0#64) cell [] ks
      (Btcd.RiscV.put (Btcd.RiscV.put (Btcd.RiscV.put (Btcd.RiscV.put u 17 (h + 16#64)) 13
        (readLE m (h + 16#64) 8)) 11 0#64) 6 (h + 48#64)) (storeLE 8 heap (h + 16#64) 0#64) := by
    refine ⟨.refl _, .nil (by rv_fact) fun i lt => ?_, ?_, by simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      fun _ _ => rfl, .refl, .refl⟩
    · have gap1 : Apart (h + 16#64, 8) (c + BitVec.ofNat 64 (8 * i), 8) :=
        offA.mono_right (part_slice (by omega))
      simp only [bucketWord]
      rw [show readLE (storeLE 8 heap (h + 16#64) 0#64) (c + BitVec.ofNat 64 (8 * i)) 8 =
        readLE heap (c + BitVec.ofNat 64 (8 * i)) 8 by rv_fact]
      exact word_zero zeros lt
    · cases ks with
      | nil => exact .inl ⟨rfl, table.row.chain⟩
      | cons x xs =>
        have still (y : Word) (mem : y ∈ x :: xs) :
            Copy heap (storeLE 8 heap (h + 16#64) 0#64) y y 8 :=
          changes_copy write (by simpa using (offX y mem).mono_right (by region))
        exact .inr ⟨x, xs, rfl, table.row.chain.1, chain.2.copied (still x (.head _))
          fun y mem => still y (List.mem_cons_of_mem _ mem)⟩
    all_goals rv_fact
  have moved := leads_headerMove (lib := lib) grow begun
  rw [← stop] at moved
  refine moved.bind fun ⟨pc, v, out⟩ ⟨at_, ks', now⟩ => ?_
  obtain rfl := at_
  have high : Part (r 2 - 64#64, 64) (r 2 - 4160#64, 4160) := by region
  have still : Copy heap (storeLE 8 heap (h + 16#64) 0#64) (r 2 - 64#64) (r 2 - 64#64) 64 := by
    have away : Apart (r 2 - 4160#64, 4160) (h, 48) := gap _ (.head _)
    exact changes_copy write (by simpa using by region)
  have total : Changes ((h + 16#64, 8) :: (c, 8 * n') :: ks.map fun x => (x, 8)) heap out :=
    (changes_parts write (by simpa using .inl .refl)).trans now.changes
  have taken : ∀ q ∈ (h + 16#64, 8) :: (c, 8 * n') :: ks.map fun x => (x, 8),
      H.Owned heap q.1 q.2 := by
    intro q mem
    simp only [List.mem_cons, List.mem_map] at mem
    rcases mem with rfl | rfl | ⟨x, mem, rfl⟩
    · exact since.owned (taken_part table.taken (show Part (h + 16#64, 8) (h, 56) by region))
    · exact H.inside _ _ _ live
    · exact since.owned (taken_part (H.inside _ _ _ (table.live x mem)) (by region))
  have loop : Since H [] _ 0 heap out := .changes total taken
  have full := (since.parts (T := moves h ks r) fun q mem =>
    ⟨_, .head _, List.mem_singleton.mp mem ▸ .refl⟩).trans loop (by simp) fun q mem => by
      simp only [List.mem_cons, List.mem_map] at mem
      rcases mem with rfl | rfl | ⟨x, mem, rfl⟩
      · exact .inl ⟨_, .tail _ (.head _), .refl⟩
      · exact .inr fresh
      · exact .inl ⟨(x, 8), by simp [moves, mem], .refl⟩
  refine reached ⟨ks', by simpa using now.perm,
    (frame.copied same1 still).copied now.later now.frame,
    (same.trans same1).trans now.later, full, ?_, now.row, now.u2, now.u6, now.u8, now.u9,
    now.u18, now.u19, now.kept⟩
  refine loop.blocks _ _ (by omega) (fun zero => null ?_) live (by simp)
  have := own.read.2 0 (by omega)
  rwa [zero] at this

/-- The array that the function returns. A table without a block for its array returns nothing. -/
def oldArray (h b : Word) (n : Nat) : List (Word × Nat) :=
  if b = h + 48#64 then [] else [(b, 8 * n)]

/-- What the function may change apart from the returned array. -/
abbrev rehashRanges (h : Word) (ks : List Word) (r : Nat → Word) : List (Word × Nat) :=
  (r 2 - 4160#64, 4160) :: (h, 24) :: ks.map fun x => (x, 8)

/-- The result of the function. The new array is at `c`. -/
private abbrev Enlarged (p : Permissions) (H : Heap (Data p)) (h b : Word) (n : Nat)
    (ks : List Word) (name : Word → Hash256) (n' : Nat) (r : Nat → Word) (m out : Memory) : Prop :=
  ∃ c ks', ks'.Perm ks ∧ TableAt p H h c n' ks' name out ∧ Unused H m (c, 8 * n') ∧
    Since H (oldArray h b n) (rehashRanges h ks r) (units (8 * n')) m out

/-- The returned array is apart from the object. -/
theorem old_apart (table : TableAt p H h b n ks name m) {q : Word × Nat}
    (mem : q ∈ oldArray h b n) : q = (b, 8 * n) ∧ Apart (h, 56) q := by
  unfold oldArray at mem
  split at mem
  · simp at mem
  · obtain rfl := List.mem_singleton.mp mem
    rcases table.held with ⟨same, _⟩ | ⟨_, gap⟩
    · exact absurd same ‹_›
    · exact ⟨rfl, gap⟩

set_option maxRecDepth 65536 in
/-- The new array and the new number of buckets go to the object. -/
private theorem rehash_end (site : RehashSite p lib H h b n ks name n' cell r m)
    (frame : GrowFrame p lib cell r heap) (same : Frozen p m heap) (perm : ks'.Perm ks)
    (since : Since H (oldArray h b n) (rehashRanges h ks r) (units (8 * n')) m heap)
    (live : H.block heap c (8 * n')) (fresh : Unused H m (c, 8 * n'))
    (own : Owned p.readable p.writable 16 (c, 8 * n'))
    (row : RowAt heap c (h + 16#64) n' (fun x => bucketOf n' (name x)) ks')
    (v2 : v 2 = r 2 - 64#64) (v8 : v 8 = h) (v9 : v 9 = BitVec.ofNat 64 n') (v18 : v 18 = c)
    (v19 : v 19 = cell) (kept : Keeps [3, 4, 21, 22, 23, 24, 25, 26, 27] v r) :
    Leads p lib ⟨coreRV64HeaderRehashBase + 148#64, v, heap⟩
      (Handed H ⟨coreRV64HeaderRehashBase, r, m⟩ (oldArray h b n ++ rehashRanges h ks r)
        fun _ out => Enlarged p H h b n ks name n' r m out) := by
  obtain ⟨_, _, heaps, bytes, link, stack, stackTaken, table, gap, r10, r11, many, dense,
    room⟩ := site
  have few : n' ≤ 2 ^ 25 := by
    have := table.small
    omega
  have ⟨host, code, s1, s8, s9, s18, s19, s20, sg⟩ := frame
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, _, null⟩ := host
  have code' := code .headerRehash
  have object := table.object
  have objectGap : Apart (r 2 - 4160#64, 4160) (h, 48) := gap _ (.head _)
  have nodeGap (x : Word) (mem : x ∈ ks) : Apart (h, 48) (x, 200) :=
    (List.pairwise_cons.mp table.apart).1 (x, 200) (by simp [mem])
  have arrayGap (x : Word) (mem : x ∈ ks) : Apart (b, 8 * n) (x, 200) :=
    (List.pairwise_cons.mp (List.pairwise_cons.mp table.apart).2).1 (x, 200) (by simp [mem])
  rv_run code'
  refine leads_pause (known := fun out => Changes [(h, 16)] heap out ∧ readLE out h 8 = c ∧
    readLE out (h + 8#64) 8 = BitVec.ofNat 64 n') ⟨by region, by rv_fact, by rv_fact⟩ ?_
  rintro out ⟨stores, start, count⟩
  have same1 := changes_frozen (p := p) stores (by simpa using by region)
  have total := same.trans same1
  have low : Part (h, 16) (h, 56) := by region
  have aside (q : Word × Nat) (mem : q ∈ oldArray h b n) (x : Word) (mine : x ∈ ks) :
      Apart q (x, 200) := (old_apart table mem).1 ▸ arrayGap x mine
  have taken : H.Owned heap h 56 := fun i lt => since.used _ (table.taken i lt)
    (outside_iff.mpr fun q mem hit => (old_apart table mem).2 _ (hits_offset lt) hit)
  have final : Since H [] _ 0 heap out := .changes stores (by simpa using taken_part taken low)
  have full := (since.after final fun q mem => .inl ⟨(h, 24), by simp, by
    rw [List.mem_singleton.mp mem]
    region⟩).less (d := units (8 * n')) (by omega)
  have parts (q : Word × Nat) (mem : q ∈ tableParts h b n ks) : Apart (c, 8 * n') q :=
    fresh.apart (table.used q mem)
  have rest : Copy m out (h + 24#64) (h + 24#64) 24 := by
    refine keeps_copy full.keeps (taken_part table.taken
      (show Part (h + 24#64, 24) (h, 56) by region)) fun q mem => ?_
    rcases List.mem_append.mp mem with mem | mem
    · exact (old_apart table mem).2.symm.mono_right (by region)
    · simp only [List.mem_cons, List.mem_map] at mem
      rcases mem with rfl | rfl | ⟨x, mine, rfl⟩
      · exact objectGap.mono_right (by region)
      · region
      · exact ((nodeGap x mine).mono (by region)).symm.mono (by region)
  have pos : 0 < 8 * n' := by omega
  have nonzero : c ≠ 0#64 := fun zero => null (by
    have := own.read.2 0 pos
    rwa [zero] at this)
  have mine (x : Word) (mem : x ∈ ks') : x ∈ ks := perm.mem_iff.mp mem
  have size := table.size
  have factor := table.factor
  have table' : TableAt p H h c n' ks' name out := by
    refine
      { object := object
        taken := final.owned taken
        array := ⟨⟨by have := own.aligned; omega, own.read⟩, own.write⟩
        held := .inr ⟨final.blocks _ _ pos nonzero live (by simp),
          (fresh.apart table.taken).symm⟩
        start := start
        count := count
        some := by omega
        dense := perm.length_eq ▸ dense
        size := by rw [perm.length_eq, ← size]; rv_fact
        small := perm.length_eq ▸ table.small
        factor := by rw [← factor]; rv_fact
        row := row.copied ?_ (fun x mem => ?_) ?_ fun x _ => Nat.mod_lt _ (by omega)
        nodes := fun x mem => (table.nodes x (mine x mem)).frozen total
        live := fun x mem => ?_
        apart := ?_
        distinct := (perm.map name).nodup_iff.mpr table.distinct }
    · exact changes_copy stores (by simpa using by region)
    · exact changes_copy stores (by
        simpa using ((nodeGap x (mine x mem)).mono (by region)).mono_right (by region))
    · exact changes_copy stores (by
        simpa using ((parts (h, 48) (by simp [tableParts])).mono_right (by region)).symm)
    · have node := (table.nodes x (mine x mem)).next
      refine full.blocks _ _ (by decide) (host.live (by region)) (table.live x (mine x mem)) ?_
      exact fun q old eq => apart_ne ((old_apart table old).1 ▸ aside q old x (mine x mem))
        (by have := table.some; omega) (by decide) ((old_apart table old).1 ▸ eq).symm
    · refine List.Pairwise.perm (table.replaced parts) ?_ fun gap => gap.symm
      exact ((perm.symm.map _).cons _).cons _
  have stay : Copy heap out (r 2 - 64#64) (r 2 - 64#64) 64 :=
    changes_copy stores (by simpa using by region)
  have ⟨host, code, s1, s8, s9, s18, s19, s20, sg⟩ := frame.copied same1 stay
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, _, null⟩ := host
  have code' := code .headerRehash
  rv_run code'
  exact handed_back link rfl (by rv_fact) (by rv_keeps) full.keeps
    ⟨c, ks', perm, table', fresh, full⟩

set_option maxRecDepth 65536 in
/-- The table gets `n'` buckets and keeps its nodes. -/
theorem leads_headerRehash (site : RehashSite p lib H h b n ks name n' cell r m) :
    Leads p lib ⟨coreRV64HeaderRehashBase, r, m⟩ (Handed H ⟨coreRV64HeaderRehashBase, r, m⟩
      (oldArray h b n ++ rehashRanges h ks r) fun _ out => ∃ c ks', ks'.Perm ks ∧
        TableAt p H h c n' ks' name out ∧ Unused H m (c, 8 * n') ∧
        Since H (oldArray h b n) (rehashRanges h ks r) (units (8 * n')) m out) := by
  have site' := site
  refine (rehash_start site).bind fun ⟨_, u, heap⟩ ⟨at_, c, frame, same, since, fresh, own, live,
    zeros, u2, u8, u9, u18, u19, kept⟩ => ?_
  obtain rfl := at_
  refine (rehash_moved site frame same since fresh own live zeros u2 u8 u9 u18 u19 kept).bind
    fun ⟨_, v, out⟩ ⟨at_, ks', perm, frame, same, since, live, row, v2, v6, v8, v9, v18, v19,
      kept⟩ => ?_
  obtain rfl := at_
  dsimp only at frame same since live row v2 v6 v8 v9 v18 v19 kept
  obtain ⟨_, _, heaps, bytes, link, stack, stackTaken, table, gap, r10, r11, many, dense,
    room⟩ := site
  have few : n' ≤ 2 ^ 25 := by
    have := table.small
    omega
  have ⟨host, code, s1, s8, s9, s18, s19, s20, sg⟩ := frame
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, _, null⟩ := host
  have code' := code .headerRehash
  have object := table.object
  have objectGap : Apart (r 2 - 4160#64, 4160) (h, 48) := gap _ (.head _)
  have nodeGap (x : Word) (mem : x ∈ ks) : Apart (h, 48) (x, 200) :=
    (List.pairwise_cons.mp table.apart).1 (x, 200) (by simp [mem])
  have fields : Copy m out h h 16 := by
    refine since.copy (taken_part table.taken (show Part (h, 16) (h, 56) by region)) fun q mem => ?_
    simp only [moves, List.mem_cons, List.mem_map] at mem
    rcases mem with rfl | rfl | ⟨x, mem, rfl⟩
    · exact objectGap.mono_right (by region)
    · region
    · exact ((nodeGap x mem).mono (by region)).symm.mono (by region)
  have start := table.start
  have count := table.count
  have value : readLE out h 8 = b := by rw [← start]; rv_fact
  have value' : readLE out (h + 8#64) 8 = BitVec.ofNat 64 n := by rw [← count]; rv_fact
  rv_run code' 148
  have wider : Since H [] (rehashRanges h ks r) (units (8 * n')) m out := by
    refine since.parts fun q mem => ?_
    simp only [moves, List.mem_cons] at mem
    rcases mem with rfl | rfl | mem
    · exact ⟨_, .head _, .refl⟩
    · exact ⟨(h, 24), by simp, by region⟩
    · exact ⟨q, by simp [rehashRanges, mem], .refl⟩
  refine leads_branch (fun inline => ?_) fun other => ?_
  · have none : oldArray h b n = [] := ite_eq_left inline
    exact rehash_end site' frame same perm (none ▸ wider) live fresh own row (by rv_fact)
      (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact) (by rv_keeps)
  · have some : oldArray h b n = [(b, 8 * n)] := ite_eq_right other
    have block : H.block m b (8 * n) := by
      rcases table.held with ⟨no, _⟩ | ⟨block, _⟩
      · exact absurd no other
      · exact block
    have size := shift_three n
    rv_run code' 148
    rw [size]
    have arrayGap : Apart (r 2 - 4160#64, 4160) (b, 8 * n) := gap (b, 8 * n) (by simp [tableParts])
    have few' := table.few
    have pos := table.some
    have wide : 8 * n < 2 ^ 64 := by omega
    have still : H.block out b (8 * n) :=
      since.blocks _ _ (by omega) (fun zero => null (by
        have := table.array.read.2 0 (by omega)
        rwa [zero] at this)) block (by simp)
    rv_heap (leads_delete (n := 8 * n) heaps) with q fin same1 keeps gone
    have deep : r 2 - 64#64 - 4096#64 = r 2 - 4160#64 := by rw [BitVec.sub_sub]; rfl
    have gone : H.Release [(r 2 - 64#64 - 4096#64, 4096)] out fin b (8 * n) := gone
    rw [deep] at gone keeps
    have low : Part (r 2 - 4160#64, 4096) (r 2 - 4160#64, 4160) := by region
    have high : Part (r 2 - 64#64, 64) (r 2 - 4160#64, 4160) := by region
    have parts (q : Word × Nat) (mem : q ∈ tableParts h b n ks) : Apart (c, 8 * n') q :=
      fresh.apart (table.used q mem)
    have copy {a : Word} {k : Nat} (own : H.Owned out a k) (one : Apart (b, 8 * n) (a, k))
        (two : Apart (r 2 - 4160#64, 4096) (a, k)) : Copy out fin a a k := by
      refine keeps_copy keeps own ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨one, two⟩
    have frame := frame.copied same1 (copy (since.owned (taken_part stackTaken high))
      (arrayGap.mono high).symm (by region))
    refine rehash_end site' frame (same.trans same1) perm
      (some ▸ (wider.before (.release gone) fun q mem =>
        ⟨_, .head _, List.mem_singleton.mp mem ▸ low⟩).less (by omega))
      (gone.blocks _ _ live ?_) fresh own (row.copied ?_ (fun x mem => ?_) ?_ fun x _ =>
        Nat.mod_lt _ (by omega)) ?_ ?_ ?_ ?_ ?_ ?_
    · exact fun eq => apart_ne (parts (b, 8 * n) (by simp [tableParts])) (by omega) (by omega) eq
    · refine copy (since.owned (taken_part table.taken
        (show Part (h + 16#64, 8) (h, 56) by region))) ?_
        ((objectGap.mono low).mono_right (by region))
      exact ((old_apart table (some ▸ .head _)).2.symm).mono_right (by region)
    · have mem := perm.mem_iff.mp mem
      exact copy (since.owned (taken_part (H.inside _ _ _ (table.live x mem))
        (show Part (x, 8) (x, 200) by region)))
        (((List.pairwise_cons.mp (List.pairwise_cons.mp table.apart).2).1 (x, 200)
          (by simp [mem])).mono_right (by region))
        (((gap (x, 200) (by simp [tableParts, mem])).mono low).mono_right (by region))
    · exact copy (H.inside _ _ _ live) (parts (b, 8 * n) (by simp [tableParts])).symm
        ((fresh.apart stackTaken).symm.mono low)
    all_goals first | rv_keeps | rv_fact

end BtcLean.Impl.ISA.RV64.Chain
