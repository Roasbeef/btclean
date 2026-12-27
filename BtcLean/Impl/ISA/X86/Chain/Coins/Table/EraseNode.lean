import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.EraseNode
import BtcLean.Impl.ISA.X86.Chain.Coins.Table.RemoveNode

/-!
# The removal of an entry that the caller has found on x86-64

`erase` of the map of the coins receives the node of an entry. It computes the bucket from the key
of the node and walks through the bucket until it finds the word that leads to the node. Then it
jumps to `_M_erase`.

Checked claims:

* `leads_eraseNode`: the cache is complete without the entry, and the function returns the next
  node.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (CacheAt CacheShape Entry OutPointAt Since bucketCell bucketWord
  changes_copy changes_frozen cutWork frontOf ofNat_zero part_slice shift_three)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

/-- A call of `erase` for the cache at `v`, whose shape is `s`. The entries are `xs`, the entry
`x` and `ys`. -/
structure EraseNodeSite (p : Permissions) (lib : Library) (H : Heap (UserData p)) (v : Word)
    (s : CacheShape) (xs : List Entry) (x : Entry) (ys : List Entry) (fs : Word)
    (r : Nat → Word) (m : Memory) : Prop where
  /-- The code and the libraries. -/
  setting : CoinSetting p lib H fs m
  /-- The return address is canonical. -/
  link : Canonical (readLE m (r 4) 8)
  /-- The direction flag is clear. -/
  df : Forward r
  /-- The stack of the function and of the functions that it calls. -/
  stack : Owned (reads p) (writes p) 16 (r 4 - 120#64, 120)
  /-- The return address can be read. -/
  top : Shown (reads p) 8 (r 4, 8)
  /-- The stack and the return address are in use. -/
  stackTaken : H.Owned m (r 4 - 120#64) 128
  /-- The cache. -/
  cache : CacheAt (user p) H v s m
  /-- The cache is not on the stack. -/
  off : ∀ f ∈ s.ranges v, Apart (r 4 - 120#64, 128) f
  /-- The place of the entry. -/
  order : s.entries = xs ++ x :: ys
  /-- It has no coin. -/
  blank : x.coin = none
  /-- Its script is in the object. -/
  short : (readLE m (x.node + 108#64) 4).toNat ≤ 28
  /-- The table. -/
  table : r 7 = v + 368#64
  /-- The node. -/
  node : r 6 = x.node

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {v fs : Word} {s : CacheShape}
  {xs ys hs mid : List Entry} {x : Entry} {r u : Nat → Word} {m heap out : Memory} {f g : Flags}

/-- Replace the registers by a variable of which only the listed facts are known. -/
private theorem leads_regs {known : (Nat → Word) → Prop} {pc : Word} {post : State → Prop}
    (now : known u) (k : ∀ z, known z → Leads p lib ⟨pc, z, g, heap, fs⟩ post) :
    Leads p lib ⟨pc, u, g, heap, fs⟩ post := k u now

set_option maxRecDepth 65536 in
/-- The walk from the word that leads to the entries behind `hs`. -/
private theorem eraseWalk (code : Linked p CoreCoinsAMD64.image heap)
    (cache : CacheAt (user p) H v s heap) (order : s.entries = hs ++ (mid ++ x :: ys))
    (u0 : u 0 = frontOf v hs) (u3 : u 3 = x.node) :
    Leads p lib ⟨coreAMD64EraseNodeBase + 80#64, u, g, heap, fs⟩
      (Reached (coreAMD64EraseNodeBase + 91#64) fs fun q out => out = heap ∧
        q 2 = frontOf v (hs ++ mid) ∧ Keeps [1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 48]
          q u) := by
  have code' := code .eraseNode
  induction mid generalizing hs u g with
  | nil =>
    rw [List.nil_append] at order
    obtain ⟨front, -, -⟩ := cache.front order
    have link := (cache.next order).1
    have own : Owned (reads p) (writes p) 8 (frontOf v hs, 8) := front
    x_run code' 91 80
    exact reached ⟨rfl, by rw [List.append_nil]; x_fact, by x_keeps⟩
  | cons d mid ih =>
    rw [List.cons_append] at order
    obtain ⟨front, -, -⟩ := cache.front order
    have link := (cache.next order).1
    have own : Owned (reads p) (writes p) 8 (frontOf v hs, 8) := front
    have differ : ¬x.node = d.node := fun eq => by
      have once := cache.nodes_once
      rw [CacheShape.nodes, order] at once
      simp only [List.map_append, List.map_cons] at once
      have once := (List.nodup_append.mp once).2.1
      exact (List.nodup_cons.mp once).1 (eq ▸ by simp)
    x_run code' 91 80
    rw [ite_eq_right differ]
    have last : frontOf v (hs ++ [d]) = d.node := by simp [frontOf]
    refine (ih (hs := hs ++ [d]) (u := _) (g := _)
      ((List.append_cons ..).symm.trans order.symm).symm (by rw [last]; x_fact)
      (by x_fact)).mono fun t => ?_
    rintro ⟨at_, tls, same, front, kept⟩
    refine ⟨at_, tls, same, by rw [front, List.append_assoc]; rfl, ?_⟩
    refine fun i mem => (kept i mem).trans ?_
    revert i
    change Keeps _ _ _
    x_keeps

set_option maxRecDepth 65536 in
/-- `erase` for the entry `x` of the cache at `v`. -/
theorem leads_eraseNode (site : EraseNodeSite p lib H v s xs x ys fs r m) :
    Leads p lib ⟨coreAMD64EraseNodeBase, r, f, m, fs⟩
      (Handed H ⟨coreAMD64EraseNodeBase, r, f, m, fs⟩ ((r 4 - 120#64, 120) :: cutWork v s)
        fun q out => q 0 = (ys.map Entry.node).headD 0#64 ∧
          CacheAt (user p) H v (s.erased x (xs ++ ys)) out ∧
          Since H [] ((r 4 - 120#64, 120) :: cutWork v s) 0 m out) := by
  obtain ⟨setting, link, df, stack, top, stackTaken, cache, off, order, blank, short, table,
    node⟩ := id site
  have mem : x ∈ s.entries := order ▸ by simp
  have entry := cache.entries x mem
  have own : Owned (reads p) (writes p) 8 (x.node, 120) := entry.own
  have key : OutPointAt (user p) (x.node + 8#64) x.key m := entry.key
  have object : Owned (reads p) (writes p) 8 (v, 456) := cache.object
  have objectOff := off _ (.head _)
  have nodeOff := cache.node_off mem off
  have k0 : readLE m (v + 368#64) 8 = s.k0 := cache.k0
  have k1 : readLE m (v + 376#64) 8 = s.k1 := cache.k1
  have count : readLE m (v + 400#64) 8 = BitVec.ofNat 64 s.count := cache.count
  have host := setting.host
  have guard := host.guard
  have guardFixed := host.guardFixed
  have code' := setting.code .eraseNode
  have linked := setting.code
  x_run code'
  have push : Changes [(r 4 - 48#64, 48)] m
      (storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 m (r 4 + 18446744073709551608#64)
        (r 12)) (r 4 + 18446744073709551600#64) (r 5)) (r 4 + 18446744073709551592#64) (r 3))
        (r 4 + 18446744073709551584#64) (readLE m (fs + 40#64) 8))
        (r 4 + 18446744073709551568#64) 6956441#64) := by region
  have key1 := key.copied (p := user p) (changes_copy push (List.forall_mem_singleton.mpr
    ((nodeOff.mono (show Part (r 4 - 48#64, 48) (r 4 - 120#64, 128) by region)).mono_right
      (show Part (x.node + 8#64, 36) (x.node, 120) by region))))
  refine leads_after (leads_outPointHash (o := x.key) host linked
    ⟨?link, ?df, ?stack, ?top, ?txid, ?bytes, ?vout, ?apart⟩) host.keep
    fun q g1 out top1 kept df1 changes1 answer same1 => ?back
  case link => x_side
  case df => x_fact
  case stack => simp only [↓readPut, subLiteral]; region
  case top => simp only [↓readPut]; region
  case txid => have := key1.shown; simp only [↓readPut]; region
  case bytes => simp only [↓readPut]; exact key1.txid
  case vout =>
    have wide_ := entry.key.vout
    rw [BitVec.add_assoc] at wide_
    simp only [↓readPut]
    rw [show x.node + 40#64 = x.node + (8#64 + 32#64) from rfl, wide_]
    exact narrow_wide _
  case apart =>
    have gap_ := (nodeOff.mono (show Part (r 4 - 72#64, 24) (r 4 - 120#64, 128) by
      region)).mono_right (show Part (x.node + 8#64, 32) (x.node, 120) by region)
    simp only [↓readPut, subLiteral]
    region
  try simp only [↓readPut, addLiterals, subLiteral, BitVec.add_assoc] at top1 changes1 answer
  simp only [↓readPut, readMemory]
  rw [show r 4 + 18446744073709551544#64 = r 4 - 72#64 by bv_omega] at changes1
  have total : Changes [(r 4 - 120#64, 120)] m out :=
    (push.parts (List.forall_mem_singleton.mpr ⟨_, .head _, by region⟩)).trans
      (changes1.parts (List.forall_mem_singleton.mpr ⟨_, .head _, by region⟩))
  have q3 : q 3 = x.node := (kept 3 (by decide)).trans (by simp only [↓readPut]; try exact node)
  have q4 : q 4 = r 4 - 40#64 := by rw [top1]; bv_omega
  have q5 : q 5 = v + 368#64 := (kept 5 (by decide)).trans
    (by simp only [↓readPut]; try exact table)
  have q12 : q 12 = BitVec.ofNat 64 s.count := (kept 12 (by decide)).trans
    (by simp only [↓readPut])
  have q13 : q 13 = r 13 := (kept 13 (by decide)).trans (by simp only [↓readPut])
  have q14 : q 14 = r 14 := (kept 14 (by decide)).trans (by simp only [↓readPut])
  have q15 : q 15 = r 15 := (kept 15 (by decide)).trans (by simp only [↓readPut])
  have wide : Changes [(r 4 - 120#64, 128)] m out :=
    total.parts (List.forall_mem_singleton.mpr ⟨_, .head _, .head (by omega)⟩)
  have step := Since.changes (H := H) wide (List.forall_mem_singleton.mpr stackTaken)
  have cache' : CacheAt (user p) H v s out :=
    cache.through (F := []) step.plain (by simpa using fun a n mem => off (a, n) mem)
  have slot {o n : Word} (read : readLE (storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 m
        (r 4 + 18446744073709551608#64) (r 12)) (r 4 + 18446744073709551600#64) (r 5))
        (r 4 + 18446744073709551592#64) (r 3)) (r 4 + 18446744073709551584#64)
        (readLE m (fs + 40#64) 8)) (r 4 + 18446744073709551568#64) 6956441#64) o 8 = n)
      (apart : Apart (r 4 - 72#64, 24) (o, 8)) : readLE out o 8 = n :=
    (read_copied (changes_copy changes1 (List.forall_mem_singleton.mpr apart))).trans read
  have s12 : readLE out (r 4 - 8#64) 8 = r 12 := slot (by x_fact) (by region)
  have s5 : readLE out (r 4 - 16#64) 8 = r 5 := slot (by x_fact) (by region)
  have s3 : readLE out (r 4 - 24#64) 8 = r 3 := slot (by x_fact) (by region)
  have back : readLE out (r 4) 8 = readLE m (r 4) 8 :=
    read_copied (changes_copy total (List.forall_mem_singleton.mpr (by region)))
  have still : Frozen (user p) m out := changes_frozen (p := user p) total
    (by simpa using stack.write)
  have sg : readLE out (r 4 - 32#64) 8 = readLE out (fs + 40#64) 8 :=
    (slot (n := readLE m (fs + 40#64) 8) (by x_fact) (by region)).trans
      (Frozen.read still guardFixed).symm
  have arrayOut : readLE out (v + 392#64) 8 = s.array := cache'.array
  obtain ⟨hs, mid, split, first⟩ := cache'.bucket_front order
  have lt := CacheShape.bucket_lt cache.some x.key
  have rem : RV64.Chain.outPointHash s.k0 s.k1 x.key % BitVec.ofNat 64 s.count =
      BitVec.ofNat 64 (s.bucketOf x.key) := by
    have few := cache.few
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_umod, toNat_small (by omega), toNat_small (by omega), CacheShape.bucketOf]
  have nonzero : ¬BitVec.ofNat 64 s.count = 0#64 := fun zero =>
    absurd (ofNat_zero (by have := cache.few; omega) zero) (by have := cache.some; omega)
  have place : Owned (reads p) (writes p) 8
      (s.array + BitVec.ofNat 64 (8 * s.bucketOf x.key), 8) :=
    (cache'.row_zone fun zero => host.null zero.2).place lt
  have code'' := (linked.frozen same1) .eraseNode
  have placeM : RV64.Span (reads p) (readLE m (v + 392#64) 8 +
      (RV64.Chain.outPointHash s.k0 s.k1 x.key % BitVec.ofNat 64 s.count) <<< 3) 8 := by
    rw [cache.array, rem, shift_three]
    exact place.read
  x_run code'' 80
  rw [cache.array, rem, shift_three, first]
  have walk := eraseWalk (lib := lib) (fs := fs) (g := Flags.unknown) (hs := hs) (mid := mid)
    (u := put (put (put q 6 (BitVec.ofNat 64 (s.bucketOf x.key))) 2
      (BitVec.ofNat 64 (s.bucketOf x.key))) 0 (frontOf v hs))
    (linked.frozen same1) cache' (by rw [order, split, List.append_assoc]) (by x_fact) (by x_fact)
  refine walk.bind fun t hold => ?_
  obtain ⟨at_, tls, same2, w2, kept2⟩ := hold
  obtain ⟨_, w, g', fin, seg'⟩ := t
  dsimp only at at_ tls same2 w2 kept2
  subst at_
  subst tls
  subst same2
  rw [← split] at w2
  have w3 : w 3 = x.node := (kept2 3 (by decide)).trans (by x_fact)
  have w4 : w 4 = r 4 - 40#64 := (kept2 4 (by decide)).trans (by x_fact)
  x_run code''
  x_run code''
  have short' : (readLE fin (x.node + 108#64) 4).toNat ≤ 28 := by
    rwa [read_copied (dst := x.node + 108#64) (n := 4) (changes_copy wide
      (List.forall_mem_singleton.mpr (nodeOff.mono_right (part_slice (o := 108) (by omega)))))]
  have taken := RV64.Chain.taken_part stackTaken
    (show Part (r 4 - 120#64, 120) (r 4 - 120#64, 128) from .head (by omega))
  have before := Since.changes (H := H) total (List.forall_mem_singleton.mpr taken)
  refine leads_regs (known := fun z => z 1 = x.node ∧ z 2 = frontOf v xs ∧ z 3 = r 3 ∧
    z 4 = r 4 ∧ z 5 = r 5 ∧ z 6 = BitVec.ofNat 64 (s.bucketOf x.key) ∧ z 7 = v + 368#64 ∧
    z 12 = r 12 ∧ Keeps [13, 14, 15] z r ∧ Forward z) ?known ?_
  case known =>
    have q13' : w 13 = r 13 := (kept2 13 (by decide)).trans (by x_fact)
    have q14' : w 14 = r 14 := (kept2 14 (by decide)).trans (by x_fact)
    have q15' : w 15 = r 15 := (kept2 15 (by decide)).trans (by x_fact)
    have q6' : w 6 = BitVec.ofNat 64 (s.bucketOf x.key) := (kept2 6 (by decide)).trans (by x_fact)
    have dfw : Forward w := by
      have := (kept2 48 (by decide)).trans (show _ = q 48 by x_fact)
      unfold Forward
      rw [this]
      exact df1
    refine ⟨by x_fact, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact,
      by x_fact, fun i mem => ?_, by x_fact⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl <;> x_fact
  rintro z ⟨z1, z2, z3, z4, z5, z6, z7, z12, same, zdf⟩
  have inner : RemoveNodeSite p lib H v s xs x ys seg' z fin :=
    { setting := site.setting.frozen still
      link := by rw [z4, back]; exact link
      df := zdf
      stack := z4 ▸ stack
      top := z4 ▸ top
      stackTaken := z4 ▸ step.owned stackTaken
      cache := cache'
      off := z4 ▸ off
      order := order
      blank := blank
      short := short'
      table := z7
      bucket := z6
      before := z2
      node := z1 }
  refine handed_tail (leads_removeNode (f := _) inner) (by rw [z4]; exact back) z4
    (fun i mem => ?keeps) fun regs last kept3 done => ?_
  case keeps =>
    simp only [saved, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact z3
    · exact z5
    · exact z12
    all_goals exact same _ (by decide)
  rw [z4] at kept3 done
  have after : Since H [] ((r 4 - 120#64, 120) :: cutWork v s) 0 m last :=
    (before.parts (by simpa using .inl .refl)).trans done.2.2 (by simp)
      fun q mem => .inl ⟨q, mem, .refl⟩
  exact ⟨after.keeps, done.1, done.2.1, after⟩

end BtcLean.Impl.ISA.X86.Chain
