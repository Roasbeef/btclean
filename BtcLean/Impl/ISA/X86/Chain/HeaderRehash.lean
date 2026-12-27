import BtcLean.Impl.ISA.RV64.Chain.HeaderRehash
import BtcLean.Impl.ISA.X86.Chain.HeaderMove
import BtcLean.Impl.ISA.X86.Chain.HeaderTable.GrowFrame
import BtcLean.Impl.ISA.X86.Chain.HeaderTable.RehashSite

/-!
  # The function that enlarges the table of all headers in Core on x86-64

  Checked claims:
  * `leads_headerRehash`: the table then has the requested number of buckets and
    the same nodes.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain hiding Host GrowFrame GrowSite RehashSite Handed Reached reached
  leads_headerRehash leads_headerMove leads_clear leads_new leads_delete leads_pause handed_back
  rehashRanges
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {h b c fs : Word} {n n' : Nat}
  {ks ks' : List Word} {name : Word → Hash256} {m heap : Memory} {r u v : Nat → Word} {f g : Flags}

set_option maxRecDepth 65536 in
/-- The new array is a new block with zeros. -/
private theorem rehash_start (site : RehashSite p lib H h b n ks name n' fs r m) :
    Leads p lib ⟨coreAMD64HeaderRehashBase, r, f, m, fs⟩
      (Reached (coreAMD64HeaderRehashBase + 94#64) fs fun u heap => ∃ c,
        GrowFrame p fs r m heap ∧ Frozen (user p) m heap ∧
        Since H [] [(r 4 - 4168#64, 4168)] (units (8 * n')) m heap ∧
        Unused H m (c, 8 * n') ∧ Owned (reads p) (writes p) 16 (c, 8 * n') ∧
        H.block heap c (8 * n') ∧ Zeros heap c (8 * n') ∧ u 4 = r 4 - 56#64 ∧ u 5 = h ∧
        u 3 = BitVec.ofNat 64 n' ∧ u 12 = c ∧ Forward u ∧ Keeps [14, 15] u r) := by
  obtain ⟨host, code, heaps, link, df, stack, top, stackTaken, table, gap, r7, r6, many, dense,
    room⟩ := site
  have few : n' ≤ 2 ^ 25 := by
    have := table.small
    omega
  have ⟨guard, guardFixed, keep, bytes, null⟩ := host
  have code' := code .headerRehash
  have size := shift_three n'
  have count : (BitVec.ofNat 64 n').toNat = n' := toNat_small (by omega)
  have wide : 8 * n' < 2 ^ 64 := by omega
  x_run code' 94
  refine leads_branch (fun yes => ?_) fun _ => ?_
  · have := congrArg BitVec.toNat yes
    rw [count] at this
    exact absurd this (by simp; omega)
  x_run code' 94
  have top_zero : (BitVec.ofNat 64 n' >>> 60 == 0#64) = true := by
    rw [beq_iff_eq]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, count, Nat.shiftRight_eq_div_pow]
    exact Nat.div_eq_of_lt (by omega)
  simp only [top_zero, Bool.true_eq_false, ↓reduceIte]
  x_run code' 94
  rw [size]
  refine leads_pause (known := fun heap => GrowFrame p fs r m heap ∧
    readLE heap (r 4 - 64#64) 8 = 2234894#64 ∧ Changes [(r 4 - 4168#64, 4168)] m heap)
    ⟨?_, by x_fact, by region⟩ ?_
  · constructor <;> x_fact
  rintro mid ⟨frame, back, old⟩
  have low : Part (r 4 - 4168#64, 4168) (r 4 - 4168#64, 4176) := .head (by decide)
  have same := changes_frozen (p := user p) old (by simpa using stack.write)
  have first : Since H [] [(r 4 - 4168#64, 4168)] 0 m mid :=
    .changes old (by simpa using taken_part stackTaken low)
  have pos : 0 < 8 * n' := by omega
  have small : 8 * n' ≤ largeLimit := by unfold largeLimit; omega
  have room := first.left (d := units (8 * n')) (by simpa using room)
  have code := frame.code
  x_heap (leads_new (n := 8 * n') heaps) with q heap same1 keeps grant
  have depth : r 4 + 18446744073709547456#64 = r 4 - 4160#64 := by bv_omega
  rw [depth] at grant keeps
  obtain ⟨c, q0⟩ : ∃ c, q 0 = c := ⟨_, rfl⟩
  rw [q0] at grant
  have part : Part (r 4 - 4160#64, 4096) (r 4 - 4168#64, 4168) := by region
  have own : Owned (reads p) (writes p) 16 (c, 8 * n') := granted_own (p := user p) grant
  have second := first.trans (.grant grant) (by simp) fun q mem =>
    .inl ⟨_, .head _, List.mem_singleton.mp mem ▸ part⟩
  have fresh := (unused_grant grant).since first
  have high : Part (r 4 - 56#64, 64) (r 4 - 4168#64, 4176) := by region
  have gapC := fresh.apart stackTaken
  have frame := frame.copied host same1 ((Since.grant grant).copy
    (first.owned (taken_part stackTaken high)) fun q mem => by
      rw [List.mem_singleton.mp mem]
      region)
  have code := frame.code
  have code' := code .headerRehash
  x_run code' 94
  x_call (leads_clear (n := 8 * n') (be := 16) bytes) with q1 out changes ⟨_, zeros⟩
  rw [depth] at changes
  have total : Changes [(c, 8 * n'), (r 4 - 4160#64, 4104)] heap out := by region
  have part' : Part (r 4 - 4160#64, 4104) (r 4 - 4168#64, 4168) := by region
  have same2 := changes_frozen (p := user p) total (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨own.write, by region⟩)
  have clear : Since H [] [(c, 8 * n'), (r 4 - 4160#64, 4104)] 0 heap out := .changes total (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨H.inside _ _ _ grant.live, second.owned (taken_part stackTaken (part'.trans low))⟩)
  have third := second.trans clear (by simp) fun q mem => by
    rcases (by simpa using mem : _ ∨ _) with rfl | rfl
    · exact .inr fresh
    · exact .inl ⟨_, .head _, part'⟩
  have still : Copy heap out (r 4 - 56#64) (r 4 - 56#64) 64 := by
    refine changes_copy total ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨gapC.mono_right high, by region⟩
  refine reached ⟨c, frame.copied host same2 still, (same.trans same1).trans same2,
    third.less (by omega), fresh, own,
    clear.blocks _ _ pos grant.nonzero grant.live (by simp), zeros, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals x_fact

/-- A word of a cleared array is zero. -/
private theorem word_zero {k i : Nat} (zeros : Zeros heap c (8 * k)) (lt : i < k) :
    readLE heap (c + BitVec.ofNat 64 (8 * i)) 8 = 0#64 := by
  have zeros' : Zeros heap (c + BitVec.ofNat 64 (8 * i)) 8 := fun j less => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact zeros _ (by omega)
  exact read_zeros zeros' (BitVec.add_zero _).symm (BitVec.add_zero _).symm (by decide)

/-- What the loop may change. -/
private abbrev moves (h : Word) (ks : List Word) (r : Nat → Word) : List (Word × Nat) :=
  (r 4 - 4168#64, 4168) :: (h + 16#64, 8) :: ks.map fun x => (x, 8)

set_option maxRecDepth 65536 in
/-- All nodes are in the new array. -/
private theorem rehash_moved (site : RehashSite p lib H h b n ks name n' fs r m)
    (frame : GrowFrame p fs r m heap) (same : Frozen (user p) m heap)
    (since : Since H [] [(r 4 - 4168#64, 4168)] (units (8 * n')) m heap)
    (fresh : Unused H m (c, 8 * n')) (own : Owned (reads p) (writes p) 16 (c, 8 * n'))
    (live : H.block heap c (8 * n')) (zeros : Zeros heap c (8 * n')) (u4 : u 4 = r 4 - 56#64)
    (u5 : u 5 = h) (u3 : u 3 = BitVec.ofNat 64 n') (u12 : u 12 = c) (df : Forward u)
    (kept : Keeps [14, 15] u r) :
    Leads p lib ⟨coreAMD64HeaderRehashBase + 94#64, u, g, heap, fs⟩
      (Reached (coreAMD64HeaderRehashBase + 169#64) fs fun v out => ∃ ks' : List Word,
        ks'.Perm ks ∧ GrowFrame p fs r m out ∧ Frozen (user p) m out ∧
        Since H [] (moves h ks r) (units (8 * n')) m out ∧ H.block out c (8 * n') ∧
        RowAt out c (h + 16#64) n' (fun x => bucketOf n' (name x)) ks' ∧
        MoveRegisters h c n' r v) := by
  obtain ⟨host, _, heaps, link, df0, stack, top, stackTaken, table, gap, r7, r6, many, dense,
    room⟩ := site
  have few : n' ≤ 2 ^ 25 := by
    have := table.small
    omega
  have ⟨guard, guardFixed, keep, bytes, null⟩ := host
  have code' := frame.code .headerRehash
  have object : Owned (reads p) (writes p) 8 (h, 56) := table.object
  have low : Part (r 4 - 4168#64, 4168) (r 4 - 4168#64, 4176) := .head (by decide)
  have parts (q : Word × Nat) (mem : q ∈ tableParts h b n ks) : Apart (c, 8 * n') q :=
    fresh.apart (table.used q mem)
  have apart := table.replaced parts
  have offs (q : Word × Nat) (mem : q ∈ tableParts h b n ks) : Copy m heap q.1 q.1 q.2 :=
    since.copy (table.used q mem) fun s inside =>
      List.mem_singleton.mp inside ▸ (gap q mem).mono low
  have object' : Copy m heap h h 48 := offs (h, 48) (by simp [tableParts])
  have node (x : Word) (mem : x ∈ ks) : Copy m heap x x 200 :=
    offs (x, 200) (by simp [tableParts, mem])
  have chain := table.row.chain.copied (copy_slice (o := 16) object' (by decide))
    fun x mem => copy_head (node x mem) (by decide)
  have write : Changes [(h + 16#64, 8)] heap (storeLE 8 heap (h + 16#64) 0#64) := by region
  have same1 := changes_frozen (p := user p) write (by simpa using by region)
  have gap' (q : Word × Nat) (mem : q ∈ tableParts h c n' ks) :
      Apart (r 4 - 4168#64, 4176) q := by
    simp only [tableParts, List.mem_cons] at mem
    rcases mem with rfl | rfl | mem
    · exact gap _ (.head _)
    · exact (fresh.apart stackTaken).symm
    · exact gap _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mem))
  have grow : GrowSite p h c n' ks name r (storeLE 8 heap (h + 16#64) 0#64) :=
    { code := frame.code.frozen same1
      null := fun zero => null zero.2
      object := object
      array := ⟨⟨by have := own.aligned; omega, own.read⟩, own.write⟩
      some := by omega
      few := few
      nodes := fun x mem => (table.nodes x mem).frozen (same.trans same1)
      links := fun x mem => (table.nodes x mem).next
      apart := apart
      gap := fun q mem => (gap' q mem).mono (by region) }
  have stop : (if readLE m (h + 16#64) 8 = 0#64 then coreAMD64HeaderRehashBase + 169#64
      else coreAMD64HeaderRehashBase + 122#64) =
      if ks = [] then coreAMD64HeaderRehashBase + 169#64
        else coreAMD64HeaderRehashBase + 122#64 := by
    cases ks with
    | nil => exact ite_eq_left (show readLE m (h + 16#64) 8 = 0#64 from table.row.chain)
    | cons x xs =>
      have next : Owned (reads p) (writes p) 8 (x, 8) := (table.nodes x (.head _)).next
      have live := host.live (a := x) (by region)
      have first : readLE m (h + 16#64) 8 = x := table.row.chain.1
      rw [first]
      exact (ite_eq_right live).trans (ite_eq_right (List.cons_ne_nil _ _)).symm
  have offA : Apart (h + 16#64, 8) (c, 8 * n') :=
    ((parts (h, 48) (by simp [tableParts])).mono_right (by region)).symm
  have offX (x : Word) (mem : x ∈ ks) : Apart (h + 16#64, 8) (x, 200) := by
    have := List.pairwise_cons.mp table.apart
    exact (this.1 (x, 200) (by simp [mem])).mono (by region)
  x_run code' 169 122
  have begun : Moving (user p) h c n' ks name (storeLE 8 heap (h + 16#64) 0#64) [] ks
      (readLE m (h + 16#64) 8) 0#64 (storeLE 8 heap (h + 16#64) 0#64) := by
    refine ⟨.refl _, .nil (by x_fact) fun i lt => ?_, ?_, by simp, .refl, .refl⟩
    · have gap1 : Apart (h + 16#64, 8) (c + BitVec.ofNat 64 (8 * i), 8) :=
        offA.mono_right (part_slice (by omega))
      simp only [bucketWord]
      rw [show readLE (storeLE 8 heap (h + 16#64) 0#64) (c + BitVec.ofNat 64 (8 * i)) 8 =
        readLE heap (c + BitVec.ofNat 64 (8 * i)) 8 by x_fact]
      exact word_zero zeros lt
    · cases ks with
      | nil => exact .inl ⟨rfl, table.row.chain⟩
      | cons x xs =>
        have still (y : Word) (mem : y ∈ x :: xs) :
            Copy heap (storeLE 8 heap (h + 16#64) 0#64) y y 8 :=
          changes_copy write (by simpa using (offX y mem).mono_right (by region))
        exact .inr ⟨x, xs, rfl, table.row.chain.1, chain.2.copied (still x (.head _))
          fun y mem => still y (List.mem_cons_of_mem _ mem)⟩
  have moved := leads_headerMove (lib := lib) (fs := fs)
    (g := bits (readLE m (h + 16#64) 8)) (u := put (put (put (put u 10 (h + 48#64)) 9
      (h + 16#64)) 8 0#64) 6 (readLE m (h + 16#64) 8)) grow (by constructor <;> x_fact)
    (by simpa only [↓readPut] using begun)
  rw [← stop] at moved
  refine moved.bind ?_
  rintro ⟨_, v, _, out, _⟩ ⟨rfl, rfl, regs, ks', now⟩
  dsimp only at now regs host frame guard guardFixed ⊢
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
  have still : Copy heap out (r 4 - 56#64) (r 4 - 56#64) 64 := by
    have high : Part (r 4 - 56#64, 64) (r 4 - 4168#64, 4176) := by region
    refine changes_copy total fun q mem => ?_
    simp only [List.mem_cons, List.mem_map] at mem
    rcases mem with rfl | rfl | ⟨x, mem, rfl⟩
    · exact (((gap (h, 48) (by simp [tableParts])).mono high).mono_right (by region)).symm
    · exact ((fresh.apart stackTaken).symm.mono high).symm
    · exact (((gap (x, 200) (by simp [tableParts, mem])).mono high).mono_right (by region)).symm
  have loop : Since H [] _ 0 heap out := .changes total taken
  have full := (since.parts (T := moves h ks r) fun q mem =>
    ⟨_, .head _, List.mem_singleton.mp mem ▸ .refl⟩).trans loop (by simp) fun q mem => by
      simp only [List.mem_cons, List.mem_map] at mem
      rcases mem with rfl | rfl | ⟨x, mem, rfl⟩
      · exact .inl ⟨_, .tail _ (.head _), .refl⟩
      · exact .inr fresh
      · exact .inl ⟨(x, 8), by simp [moves, mem], .refl⟩
  have after := same1.trans now.later
  refine reached ⟨ks', by simpa using now.perm, frame.copied host after still, same.trans after,
    full, ?_, now.row, regs⟩
  refine loop.blocks _ _ (by omega) (fun zero => null ?_) live (by simp)
  have := (own.read.2 0 (by omega)).2
  rwa [zero] at this

/-- What the function may change apart from the returned array. -/
abbrev rehashRanges (h : Word) (ks : List Word) (r : Nat → Word) : List (Word × Nat) :=
  (r 4 - 4168#64, 4168) :: (h, 24) :: ks.map fun x => (x, 8)

/-- The result of the function. The new array is at `c`. -/
private abbrev Enlarged (p : Permissions) (H : Heap (UserData p)) (h b : Word) (n : Nat)
    (ks : List Word) (name : Word → Hash256) (n' : Nat) (r : Nat → Word) (m out : Memory) : Prop :=
  ∃ c ks', ks'.Perm ks ∧ TableAt (user p) H h c n' ks' name out ∧ Unused H m (c, 8 * n') ∧
    Since H (oldArray h b n) (rehashRanges h ks r) (units (8 * n')) m out

set_option maxRecDepth 65536 in
/-- The new array and the new number of buckets go to the object. -/
private theorem rehash_end (site : RehashSite p lib H h b n ks name n' fs r m)
    (frame : GrowFrame p fs r m heap) (same : Frozen (user p) m heap) (perm : ks'.Perm ks)
    (since : Since H (oldArray h b n) (rehashRanges h ks r) (units (8 * n')) m heap)
    (live : H.block heap c (8 * n')) (fresh : Unused H m (c, 8 * n'))
    (own : Owned (reads p) (writes p) 16 (c, 8 * n'))
    (row : RowAt heap c (h + 16#64) n' (fun x => bucketOf n' (name x)) ks')
    (v4 : v 4 = r 4 - 56#64) (v5 : v 5 = h) (v3 : v 3 = BitVec.ofNat 64 n') (v12 : v 12 = c)
    (df : Forward v) (kept : Keeps [14, 15] v r) :
    Leads p lib ⟨coreAMD64HeaderRehashBase + 191#64, v, g, heap, fs⟩
      (Handed H ⟨coreAMD64HeaderRehashBase, r, f, m, fs⟩ (oldArray h b n ++ rehashRanges h ks r)
        fun _ out => Enlarged p H h b n ks name n' r m out) := by
  obtain ⟨host, _, heaps, link, df0, stack, top, stackTaken, table, gap, r7, r6, many, dense,
    room⟩ := site
  have few : n' ≤ 2 ^ 25 := by
    have := table.small
    omega
  have ⟨code, back, s13, s12, s5, s3, sg⟩ := frame
  have ⟨guard, guardFixed, keep, bytes, null⟩ := host
  have code' := code .headerRehash
  have object : Owned (reads p) (writes p) 8 (h, 56) := table.object
  have objectGap : Apart (r 4 - 4168#64, 4176) (h, 48) := gap _ (.head _)
  have nodeGap (x : Word) (mem : x ∈ ks) : Apart (h, 48) (x, 200) :=
    (List.pairwise_cons.mp table.apart).1 (x, 200) (by simp [mem])
  have arrayGap (x : Word) (mem : x ∈ ks) : Apart (b, 8 * n) (x, 200) :=
    (List.pairwise_cons.mp (List.pairwise_cons.mp table.apart).2).1 (x, 200) (by simp [mem])
  x_run code' 199
  refine leads_pause (known := fun out => Changes [(h, 16)] heap out ∧ readLE out h 8 = c ∧
    readLE out (h + 8#64) 8 = BitVec.ofNat 64 n') ⟨by region, by x_fact, by x_fact⟩ ?_
  rintro out ⟨stores, start, count⟩
  have same1 := changes_frozen (p := user p) stores (by simpa using by region)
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
      · exact (objectGap.mono (.head (by decide))).mono_right (by region)
      · region
      · exact ((nodeGap x mine).mono (by region)).symm.mono (by region)
  have pos : 0 < 8 * n' := by omega
  have nonzero : c ≠ 0#64 := fun zero => null (by
    have := (own.read.2 0 pos).2
    rwa [zero] at this)
  have mine (x : Word) (mem : x ∈ ks') : x ∈ ks := perm.mem_iff.mp mem
  have size := table.size
  have factor := table.factor
  have table' : TableAt (user p) H h c n' ks' name out := by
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
        size := by rw [perm.length_eq, ← size]; x_fact
        small := perm.length_eq ▸ table.small
        factor := by rw [← factor]; x_fact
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
    · have node : Owned (reads p) (writes p) 8 (x, 8) := (table.nodes x (mine x mem)).next
      refine full.blocks _ _ (by decide) (host.live (by region)) (table.live x (mine x mem)) ?_
      exact fun q old eq => apart_ne ((old_apart table old).1 ▸ aside q old x (mine x mem))
        (by have := table.some; omega) (by decide) ((old_apart table old).1 ▸ eq).symm
    · refine List.Pairwise.perm (table.replaced parts) ?_ fun gap => gap.symm
      exact ((perm.symm.map _).cons _).cons _
  have stay : Copy heap out (r 4 - 56#64) (r 4 - 56#64) 64 :=
    changes_copy stores (by simpa using by region)
  have ⟨code, back, s13, s12, s5, s3, sg⟩ := frame.copied host same1 stay
  have code' := code .headerRehash
  x_run code'
  x_run code'
  exact handed_back (by x_fact) (by x_fact) (by x_keeps) (by x_side) full.keeps
    ⟨c, ks', perm, table', fresh, full⟩

set_option maxRecDepth 65536 in
/-- The table gets `n'` buckets and keeps its nodes. -/
theorem leads_headerRehash (site : RehashSite p lib H h b n ks name n' fs r m) :
    Leads p lib ⟨coreAMD64HeaderRehashBase, r, f, m, fs⟩
      (Handed H ⟨coreAMD64HeaderRehashBase, r, f, m, fs⟩ (oldArray h b n ++ rehashRanges h ks r)
        fun _ out => ∃ c ks', ks'.Perm ks ∧ TableAt (user p) H h c n' ks' name out ∧
          Unused H m (c, 8 * n') ∧
          Since H (oldArray h b n) (rehashRanges h ks r) (units (8 * n')) m out) := by
  have site' := site
  refine (rehash_start site).bind ?_
  rintro ⟨_, u, _, heap, _⟩ ⟨rfl, rfl, c, frame, same, since, fresh, own, live, zeros, u4, u5,
    u3, u12, df, kept⟩
  refine (rehash_moved site frame same since fresh own live zeros u4 u5 u3 u12 df kept).bind ?_
  rintro ⟨_, v, g, out, _⟩ ⟨rfl, rfl, ks', perm, frame, same, since, live, row, v4, v5, v3, v12,
    v9, v10, df, kept⟩
  dsimp only at frame same since live row v4 v5 v3 v12 v9 v10 df kept site site' ⊢
  obtain ⟨host, _, heaps, link, df0, stack, top, stackTaken, table, gap, r7, r6, many, dense,
    room⟩ := site
  have few : n' ≤ 2 ^ 25 := by
    have := table.small
    omega
  have ⟨code, back, s13, s12, s5, s3, sg⟩ := frame
  have ⟨guard, guardFixed, keep, bytes, null⟩ := host
  have code' := code .headerRehash
  have object : Owned (reads p) (writes p) 8 (h, 56) := table.object
  have objectGap : Apart (r 4 - 4168#64, 4176) (h, 48) := gap _ (.head _)
  have nodeGap (x : Word) (mem : x ∈ ks) : Apart (h, 48) (x, 200) :=
    (List.pairwise_cons.mp table.apart).1 (x, 200) (by simp [mem])
  have fields : Copy m out h h 16 := by
    refine since.copy (taken_part table.taken (show Part (h, 16) (h, 56) by region)) fun q mem => ?_
    simp only [moves, List.mem_cons, List.mem_map] at mem
    rcases mem with rfl | rfl | ⟨x, mem, rfl⟩
    · exact (objectGap.mono (.head (by decide))).mono_right (by region)
    · region
    · exact ((nodeGap x mem).mono (by region)).symm.mono (by region)
  have start := table.start
  have count := table.count
  have value : readLE out h 8 = b := by rw [← start]; x_fact
  have value' : readLE out (h + 8#64) 8 = BitVec.ofNat 64 n := by rw [← count]; x_fact
  x_run code' 191
  have wider : Since H [] (rehashRanges h ks r) (units (8 * n')) m out := by
    refine since.parts fun q mem => ?_
    simp only [moves, List.mem_cons] at mem
    rcases mem with rfl | rfl | mem
    · exact ⟨_, .head _, .refl⟩
    · exact ⟨(h, 24), by simp, by region⟩
    · exact ⟨q, by simp [rehashRanges, mem], .refl⟩
  refine leads_branch (fun inline => ?_) fun other => ?_
  · have none : oldArray h b n = [] := ite_eq_left inline
    exact rehash_end site' frame same perm (none ▸ wider) live fresh own row (by x_fact)
      (by x_fact) (by x_fact) (by x_fact) (by x_fact) (by x_keeps)
  · have some : oldArray h b n = [(b, 8 * n)] := ite_eq_right other
    have block : H.block m b (8 * n) := by
      rcases table.held with ⟨no, _⟩ | ⟨block, _⟩
      · exact absurd no other
      · exact block
    have size := shift_three n
    x_run code' 191
    rw [size]
    have arrayGap : Apart (r 4 - 4168#64, 4176) (b, 8 * n) := gap (b, 8 * n) (by simp [tableParts])
    have few' := table.few
    have pos := table.some
    have wide : 8 * n < 2 ^ 64 := by omega
    have still : H.block out b (8 * n) :=
      since.blocks _ _ (by omega) (fun zero => null (by
        have := (table.array.read.2 0 (by omega)).2
        rwa [zero] at this)) block (by simp)
    have low : Part (r 4 - 4160#64, 4104) (r 4 - 4168#64, 4168) := by region
    have deep : Part (r 4 - 4168#64, 4168) (r 4 - 4168#64, 4176) := .head (by decide)
    refine leads_pause (known := fun mid => Changes [(r 4 - 4160#64, 4104)] out mid ∧
      readLE mid (r 4 - 64#64) 8 = 2235007#64) ⟨by region, by x_fact⟩ ?_
    rintro mid ⟨pushed, ret⟩
    have same0 := changes_frozen (p := user p) pushed (by simpa using by region)
    have step0 : Since H [] [(r 4 - 4160#64, 4104)] 0 out mid :=
      .changes pushed (by simpa using since.owned (taken_part stackTaken (low.trans deep)))
    have still : H.block mid b (8 * n) :=
      step0.blocks _ _ (by omega) (fun zero => null (by
        have := (table.array.read.2 0 (by omega)).2
        rwa [zero] at this)) still (by simp)
    x_heap (leads_delete (n := 8 * n) heaps) with q fin same1 keeps gone
    have depth : r 4 + 18446744073709547456#64 = r 4 - 4160#64 := by bv_omega
    rw [depth] at gone keeps
    have low' : Part (r 4 - 4160#64, 4096) (r 4 - 4160#64, 4104) := .head (by decide)
    have high : Part (r 4 - 56#64, 64) (r 4 - 4168#64, 4176) := by region
    have parts (q : Word × Nat) (mem : q ∈ tableParts h b n ks) : Apart (c, 8 * n') q :=
      fresh.apart (table.used q mem)
    have copy {a : Word} {k : Nat} (own : H.Owned out a k) (one : Apart (b, 8 * n) (a, k))
        (two : Apart (r 4 - 4160#64, 4104) (a, k)) : Copy out fin a a k := by
      have second : Copy mid fin a a k := by
        refine keeps_copy keeps (step0.owned own) ?_
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨one, two.mono low'⟩
      exact fun i lt => (second i lt).trans (step0.copy own (by simpa using two) i lt)
    have frame := frame.copied host (same0.trans same1)
      (copy (since.owned (taken_part stackTaken high)) (arrayGap.mono high).symm (by region))
    have wider : Since H [] (rehashRanges h ks r) (units (8 * n')) m mid :=
      (wider.trans step0 (by simp) fun q mem =>
        .inl ⟨_, .head _, List.mem_singleton.mp mem ▸ low⟩).less (by omega)
    have live := step0.blocks _ _ (by omega) (fun zero => null (by
      have := (own.read.2 0 (by omega)).2
      rwa [zero] at this)) live (by simp)
    refine rehash_end site' frame ((same.trans same0).trans same1) perm
      (some ▸ (wider.before (.release gone) fun q mem =>
        ⟨_, .head _, List.mem_singleton.mp mem ▸ low'.trans low⟩).less (by omega))
      (gone.blocks _ _ live ?_) fresh own (row.copied ?_ (fun x mem => ?_) ?_ fun x _ =>
        Nat.mod_lt _ (by omega)) ?_ ?_ ?_ ?_ ?_ ?_
    · exact fun eq => apart_ne (parts (b, 8 * n) (by simp [tableParts])) (by omega) (by omega) eq
    · refine copy (since.owned (taken_part table.taken
        (show Part (h + 16#64, 8) (h, 56) by region))) ?_
        ((objectGap.mono (low.trans deep)).mono_right (by region))
      exact ((old_apart table (some ▸ .head _)).2.symm).mono_right (by region)
    · have mem := perm.mem_iff.mp mem
      exact copy (since.owned (taken_part (H.inside _ _ _ (table.live x mem))
        (show Part (x, 8) (x, 200) by region)))
        (((List.pairwise_cons.mp (List.pairwise_cons.mp table.apart).2).1 (x, 200)
          (by simp [mem])).mono_right (by region))
        (((gap (x, 200) (by simp [tableParts, mem])).mono (low.trans deep)).mono_right (by region))
    · exact copy (H.inside _ _ _ ‹_›) (parts (b, 8 * n) (by simp [tableParts])).symm
        ((fresh.apart stackTaken).symm.mono (low.trans deep))
    all_goals first | x_keeps | x_fact

end BtcLean.Impl.ISA.X86.Chain
