import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.FindNode
import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.RemoveNode
import BtcLean.Impl.ISA.RV64.Chain.SinceAfter

/-!
# The removal of an entry that the caller has found

`erase` of the map of the coins receives the node of an entry. It computes the bucket from the key
of the node and walks through the bucket until it finds the word that leads to the node. Then it
hands over to `_M_erase`.

Checked claims:

* `CacheAt.bucket_front`: the word of the bucket of an entry leads to an entry of the list that is
  not behind the entry.
* `leads_eraseNode`: the cache is complete without the entry, and the function returns the next
  node.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

/-- A call of `erase` for the cache at `v`, whose shape is `s`. The entries are `xs`, the entry
`x` and `ys`. -/
structure EraseNodeSite (p : Permissions) (lib : Library) (H : Heap (Data p)) (v : Word)
    (s : CacheShape) (xs : List Entry) (x : Entry) (ys : List Entry) (cell : Word)
    (r : Nat → Word) (m : Memory) : Prop where
  /-- The code and the libraries. -/
  setting : CoinSetting p lib H cell m
  /-- The return address is even. -/
  link : (r 1).toNat % 2 = 0
  /-- The stack of the function and of the functions that it calls. -/
  stack : Owned p.readable p.writable 16 (r 2 - 192#64, 192)
  /-- The stack is in use. -/
  stackTaken : H.Owned m (r 2 - 192#64) 192
  /-- The cache. -/
  cache : CacheAt p H v s m
  /-- The cache is not on the stack. -/
  off : ∀ f ∈ s.ranges v, Apart (r 2 - 192#64, 192) f
  /-- The place of the entry. -/
  order : s.entries = xs ++ x :: ys
  /-- It has no coin. -/
  blank : x.coin = none
  /-- Its script is in the object. -/
  short : (readLE m (x.node + 108#64) 4).toNat ≤ 28
  /-- The table. -/
  table : r 10 = v + 368#64
  /-- The node. -/
  node : r 11 = x.node

/-- The frame of `erase` has 64 bytes and five registers. -/
abbrev eraseSaves : List (Nat × Nat) := [(8, 1), (16, 8), (24, 9), (32, 18), (40, 19)]

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {v cell : Word} {s : CacheShape}
  {xs ys hs mid : List Entry} {x : Entry} {r u : Nat → Word} {m heap out : Memory}

/-- Replace the registers by variables of which only the listed facts are known. -/
theorem leads_known {known : (Nat → Word) → Prop} {pc : Word} {post : State → Prop} (now : known r)
    (k : ∀ q, known q → Leads p lib ⟨pc, q, m⟩ post) : Leads p lib ⟨pc, r, m⟩ post :=
  k r now

/-- The word of the bucket of the entry `x` leads to an entry that is not behind `x`. -/
theorem CacheAt.bucket_front (cache : CacheAt p H v s m) (order : s.entries = xs ++ x :: ys) :
    ∃ hs mid, xs = hs ++ mid ∧
      readLE m (s.array + BitVec.ofNat 64 (8 * s.bucketOf x.key)) 8 = frontOf v hs := by
  obtain ⟨before, mine, after, eq, -, outside, first⟩ := cache.bucket x.key
  have out : x ∉ before ++ after := fun mem => outside x mem rfl
  rw [order] at eq
  rcases List.append_eq_append_iff.mp eq with ⟨as, one, two⟩ | ⟨bs, one, two⟩
  · cases as with
    | nil =>
      refine ⟨xs, [], (List.append_nil _).symm, ?_⟩
      rw [List.append_nil] at one
      rw [first, one, ite_eq_right]
      rintro rfl
      refine out (List.mem_append_right _ ?_)
      simp only [List.nil_append] at two
      exact two ▸ .head _
    | cons a as =>
      obtain rfl : x = a := (List.cons_eq_cons.mp two).1
      exact absurd (List.mem_append_left _ (one ▸ by simp)) out
  · refine ⟨before, bs, one, ?_⟩
    rw [first, ite_eq_right]
    rintro rfl
    refine out (List.mem_append_right _ ?_)
    simp only [List.nil_append] at two
    exact two ▸ by simp

set_option maxRecDepth 65536 in
/-- The walk from the word that leads to the entries behind `hs`. -/
private theorem eraseWalk (code : Linked p CoreCoinsRV64.image heap) (cache : CacheAt p H v s heap)
    (order : s.entries = hs ++ (mid ++ x :: ys)) (u13 : u 13 = frontOf v hs)
    (u8 : u 8 = x.node) :
    Leads p lib ⟨coreRV64EraseNodeBase + 68#64, u, heap⟩
      (Reached (coreRV64EraseNodeBase + 76#64) fun q out => out = heap ∧
        q 12 = frontOf v (hs ++ mid) ∧ q 13 = x.node ∧
        Keeps [1, 2, 3, 4, 8, 9, 10, 11, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27] q u) := by
  have code' := code .eraseNode
  induction mid generalizing hs u with
  | nil =>
    rw [List.nil_append] at order
    obtain ⟨front, -, -⟩ := cache.front order
    have link := (cache.next order).1
    rv_run code' 76 68
    exact reached ⟨rfl, by rw [List.append_nil]; rv_fact, by rv_fact, by rv_keeps⟩
  | cons d mid ih =>
    rw [List.cons_append] at order
    obtain ⟨front, -, -⟩ := cache.front order
    have link := (cache.next order).1
    have differ : d.node ≠ x.node := fun eq => by
      have once := cache.nodes_once
      rw [CacheShape.nodes, order] at once
      simp only [List.map_append, List.map_cons] at once
      have once := (List.nodup_append.mp once).2.1
      exact (List.nodup_cons.mp once).1 (eq ▸ by simp)
    rv_run code' 76 68
    rw [ite_eq_right differ]
    have last : frontOf v (hs ++ [d]) = d.node := by simp [frontOf]
    refine (ih (hs := hs ++ [d]) (u := _) ((List.append_cons ..).symm.trans order.symm).symm
      (by rw [last]; rv_fact) (by rv_fact)).mono fun t => ?_
    rintro ⟨at_, same, front, node, kept⟩
    refine ⟨at_, same, by rw [front, List.append_assoc]; rfl, node, ?_⟩
    refine fun i mem => (kept i mem).trans ?_
    revert i
    change Keeps _ _ _
    rv_keeps

set_option maxRecDepth 65536 in
/-- `erase` for the entry `x` of the cache at `v`. -/
theorem leads_eraseNode (site : EraseNodeSite p lib H v s xs x ys cell r m) :
    Leads p lib ⟨coreRV64EraseNodeBase, r, m⟩ (Handed H ⟨coreRV64EraseNodeBase, r, m⟩
      ((r 2 - 192#64, 192) :: cutWork v s) fun q out =>
        q 10 = (ys.map Entry.node).headD 0#64 ∧
        CacheAt p H v (s.erased x (xs ++ ys)) out ∧
        Since H [] ((r 2 - 192#64, 192) :: cutWork v s) 0 m out) := by
  obtain ⟨setting, link, stack, stackTaken, cache, off, order, blank, short, table, node⟩ := site
  have mem : x ∈ s.entries := order ▸ by simp
  have entry := cache.entries x mem
  have own := entry.own
  have key := entry.key
  have object := cache.object
  have objectOff := off _ (.head _)
  have nodeOff := cache.node_off mem off
  have k0 := cache.k0
  have k1 := cache.k1
  have count := cache.count
  have rem := bucket_rem cache x.key
  have index := shift_three (s.bucketOf x.key)
  have place := shown_word cache.owned.toShown (CacheShape.bucket_lt cache.some x.key)
  have offB := (cache.array_off off).mono_right
    (part_slice (a := s.array) (n := 8 * s.count) (o := 8 * s.bucketOf x.key) (k := 8) (by
      have := CacheShape.bucket_lt cache.some x.key
      omega))
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, -⟩ := id setting.host
  have start := fun (fin : Memory) (still : Frozen p m fin) => setting.frozen still
  have later := fun (fin : Memory) (changes : Changes [(r 2 - 192#64, 192)] m fin) =>
    (Since.changes (H := H) changes (List.forall_mem_singleton.mpr stackTaken))
  have cached := fun (fin : Memory) (changes : Changes [(r 2 - 192#64, 192)] m fin) =>
    cache.through (F := []) (later fin changes).plain (by simpa using fun a n mem => off (a, n) mem)
  have code' := setting.code .eraseNode
  rv_run code' 46
  refine leads_pause (known := fun out => Changes [(r 2 - 192#64, 192)] m out ∧
    SavedAt r out eraseSaves ∧ readLE out (r 2 - 56#64) 8 = readLE out cell 8) ?_ ?_
  · refine ⟨?_, ⟨?_, ?_, ?_, ?_, ?_, trivial⟩, ?_⟩ <;> rv_fact
  rintro heap ⟨all, saved, sg⟩
  simp only [SavedAt, and_true] at saved
  obtain ⟨s1, s8, s9, s18, s19⟩ := saved
  have still : Frozen p m heap := changes_frozen all (by simpa using stack.write)
  have key' : OutPointAt p (x.node + 8#64) x.key heap :=
    key.copied (changes_copy all (List.forall_mem_singleton.mpr
      (nodeOff.mono_right (part_slice (o := 8) (by omega)))))
  have vout : readLE m (x.node + 40#64) 4 = readLE heap (x.node + 40#64) 4 :=
    (read_copied (changes_copy all (List.forall_mem_singleton.mpr
      (nodeOff.mono_right (part_slice (o := 40) (by omega)))))).symm
  have cache' := cached heap all
  have array := cache'.array
  obtain ⟨hs, mid, split, first⟩ := cache'.bucket_front order
  replace all := fun _ : Unit => all
  have setting := start heap still
  clear code'
  have code' := setting.code .eraseNode
  rv_run code'
  rv_call (leads_keyHash (o := x.key) setting) with q out changes1 answer
  have code' := setting.code .eraseNode
  rv_run code' 60
  rw [rem]
  rv_run code' 66
  rw [index]
  rv_run code' 68
  have all : Changes [(r 2 - 192#64, 192)] m out := by
    have all := all ()
    rv_fact
  refine (eraseWalk (hs := hs) (mid := mid) setting.code (cached out all)
    (by rw [order, split, List.append_assoc])
    (by rv_fact) (by rv_fact)).bind fun t hold => ?_
  obtain ⟨at_, same, w12, w13, kept⟩ := hold
  obtain ⟨_, w, fin⟩ := t
  dsimp only at at_ same w12 w13 kept
  subst at_
  subst same
  rw [← split] at w12
  have cacheO := cached fin all
  have short' : (readLE fin (x.node + 108#64) 4).toNat ≤ 28 := by
    rwa [read_copied (dst := x.node + 108#64) (n := 4) (changes_copy all
      (List.forall_mem_singleton.mpr (nodeOff.mono_right (part_slice (o := 108) (by omega)))))]
  have step := later fin all
  replace all := fun _ : Unit => all
  rv_run code'
  rv_run code'
  refine leads_known (known := fun q => q 1 = r 1 ∧ q 2 = r 2 ∧ q 10 = v + 368#64 ∧
    q 11 = BitVec.ofNat 64 (s.bucketOf x.key) ∧ q 12 = frontOf v xs ∧ q 13 = x.node ∧
    Keeps CoreSha.saved q r) ?_ ?_
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rv_fact
  rintro z ⟨z1, z2, z10, z11, z12, z13, same⟩
  have inner : RemoveNodeSite p lib H v s xs x ys cell z fin :=
    ⟨setting, z1 ▸ link, z2 ▸ stack, z2 ▸ step.owned stackTaken, cacheO, z2 ▸ off, order, blank,
      short', z10, z11, z12, z13⟩
  refine (leads_removeNode inner).mono fun t => ?_
  obtain ⟨_, q, out⟩ := t
  rintro ⟨⟨back, top, regs⟩, -, first, done, change⟩
  rw [z2] at change
  have total : Since H [] ((r 2 - 192#64, 192) :: cutWork v s) 0 m out :=
    (step.parts (by simpa using .inl .refl)).trans change (by simp)
      fun q mem => .inl ⟨q, mem, .refl⟩
  exact ⟨⟨back.trans z1, top.trans z2, fun i mem => (regs i mem).trans (same i mem)⟩,
    total.keeps, first, done, total⟩

end BtcLean.Impl.ISA.RV64.Chain
