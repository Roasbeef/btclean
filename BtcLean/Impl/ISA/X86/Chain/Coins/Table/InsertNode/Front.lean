import BtcLean.Impl.ISA.X86.Chain.Coins.OutPointHash
import BtcLean.Impl.ISA.X86.Chain.Coins.Table.InsertNode.Link

/-!
# A new node at the front of the list of a coin cache on x86-64

The bucket of the new node is empty. The node becomes the first one of the list. If there was
another first node, then the word of its bucket gets the address of the new node.

Checked claims:

* `insertEmpty`: the node is in the list.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (CacheAt CacheShape Entry OutPointAt RowAt bucketCell
  bucketWord changes_copy changes_frozen copy_slice link_cell link_work linkCells outPointHash
  part_slice placeCells shift_three)
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {v fs : Word}
  {s z : CacheShape} {e : Entry} {r u w : Nat → Word} {m heap out : Memory} {c : Nat}
  {name : Word → OutPoint} {g : Flags}

/-- The list and the buckets after the writes for a node of an empty bucket. -/
private theorem InsertReady.front (site : InsertNodeSite p lib H v s e fs r m)
    (now : InsertReady p lib H fs v s e r m z c u heap)
    (named : name e.node = e.key ∧ ∀ d ∈ z.entries, name d.node = d.key)
    (row : RowAt heap z.array (v + 408#64) z.count (fun y => z.bucketOf (name y)) z.nodes)
    (empty : bucketWord heap z.array (z.bucketOf (name e.node)) = 0#64)
    (changes : Changes (placeCells (v + 408#64) z.array e.node (fun y => z.bucketOf (name y))
      z.nodes ++ [(r 4 - 88#64, 32)]) heap out)
    (link : readLE out e.node 8 = readLE heap (v + 408#64) 8)
    (first : readLE out (v + 408#64) 8 = e.node)
    (here : bucketWord out z.array (z.bucketOf (name e.node)) = v + 408#64)
    (head : ∀ y ∈ z.nodes.head?, bucketWord out z.array (z.bucketOf (name y)) = e.node)
    (kept : RV64.Wide.Keeps [3, 4, 12, 15] w u) (df : Forward w) :
    InsertTied p lib H fs v s e r m z c heap w out := by
  have cache := now.cache
  have extra : z.extra = [e.range] := now.same.2.2.2.2.trans site.extra
  have lone : e.range ∈ z.extra := extra ▸ .head _
  have zone := cache.link_zone now.entry.own lone fun zero => site.setting.host.null zero.2
  have stack := site.stack
  have low : Part (r 4 - 88#64, 32) (r 4 - 4352#64, 4296) := by region
  have inside (y : Word) : z.bucketOf (name y) < z.count :=
    CacheShape.bucket_lt cache.some (name y)
  have far : ∀ f ∈ z.ranges v, Apart (r 4 - 88#64, 32) f := fun f mem =>
    (now.spread.apart site.stackTaken (fun g inside => (site.off g inside).symm) f
      mem).symm.mono (show Part (r 4 - 88#64, 32) (r 4 - 4360#64, 4368) by region)
  have away (q : Word × Nat) (mem : q ∈ linkCells v z e) : Apart (r 4 - 88#64, 32) q := by
    obtain ⟨w, inside, one⟩ := link_work mem
    obtain ⟨f, inside, two⟩ := cache.link_inside lone w inside
    exact (far f inside).mono_right (one.trans two)
  have array : (z.array, 8 * z.count) ∈ linkCells v z e := .tail _ (.tail _ (.head _))
  have row := row.placed_beside zone inside empty changes (List.forall_mem_singleton.mpr
    ⟨fun y mem => away _ (link_cell mem), away _ array⟩) link first here head
  have few := cache.few
  have bucket (y : Word) : ∃ w ∈ (r 4 - 4352#64, 4296) :: linkCells v z e,
      Part (bucketCell z.array (z.bucketOf (name y))) w :=
    ⟨_, .tail _ array, part_slice (by have := inside y; omega)⟩
  have parts : ∀ q ∈ placeCells (v + 408#64) z.array e.node (fun y => z.bucketOf (name y))
      z.nodes ++ [(r 4 - 88#64, 32)], ∃ w ∈ (r 4 - 4352#64, 4296) :: linkCells v z e,
        Part q w := by
    refine List.forall_mem_append.mpr ⟨?_, List.forall_mem_singleton.mpr ⟨_, .head _, low⟩⟩
    simp only [placeCells, List.forall_mem_cons, List.mem_map]
    refine ⟨⟨_, .tail _ (link_cell (by simp)), .refl⟩, ⟨_, .tail _ (link_cell (.head _)), .refl⟩,
      bucket e.node, ?_⟩
    rintro q ⟨y, -, rfl⟩
    exact bucket y
  refine now.tied site (changes.parts parts) named .rfl row
    (changes_frozen (p := user p) changes ?_) kept df
  refine List.forall_mem_append.mpr ⟨?_, List.forall_mem_singleton.mpr (by
    change RV64.Span (writes p) (r 4 - 88#64) 32
    region)⟩
  simp only [placeCells, List.forall_mem_cons, List.mem_map]
  refine ⟨(zone.own _ (by simp)).write, (zone.own _ (.head _)).write,
    (zone.place (inside _)).write, ?_⟩
  rintro q ⟨y, -, rfl⟩
  exact (zone.place (inside y)).write

set_option maxRecDepth 65536 in
/-- The entry is the first one of the list. The function loads its hash code and changes the word
of its bucket. -/
private theorem insert_lead {y : Entry} (site : InsertNodeSite p lib H v s e fs r m)
    (now : InsertReady p lib H fs v s e r m z c u heap) (mem : y ∈ z.entries)
    (changes : Changes [(e.node, 8), (v + 408#64, 8)] heap out)
    (still : Frozen (user p) heap out)
    (link : readLE out e.node 8 = y.node) (first : readLE out (v + 408#64) 8 = e.node)
    (kept : RV64.Wide.Keeps [3, 4, 12, 15] w u) (df : Forward w)
    (w2 : w 2 = y.node)
    (w5 : w 5 = BitVec.ofNat 64 (8 * z.bucketOf e.key)) (w13 : w 13 = z.array)
    (differ : z.bucketOf y.key ≠ z.bucketOf e.key) :
    Leads p lib ⟨coreAMD64InsertNodeBase + 205#64, w, g, out, fs⟩
      (Reached (coreAMD64InsertNodeBase + 108#64) fs fun q fin =>
        Changes [(e.node, 8), (v + 408#64, 8), bucketCell z.array (z.bucketOf e.key),
          bucketCell z.array (z.bucketOf y.key), (r 4 - 88#64, 32)] heap fin ∧
        readLE fin e.node 8 = y.node ∧ readLE fin (v + 408#64) 8 = e.node ∧
        bucketWord fin z.array (z.bucketOf e.key) = v + 408#64 ∧
        bucketWord fin z.array (z.bucketOf y.key) = e.node ∧
        RV64.Wide.Keeps [3, 4, 12, 15] q u ∧ Forward q) := by
  have cache := now.cache
  have extra : z.extra = [e.range] := now.same.2.2.2.2.trans site.extra
  have lone : e.range ∈ z.extra := extra ▸ .head _
  have zone := cache.link_zone now.entry.own lone fun zero => site.setting.host.null zero.2
  have stack := site.stack
  have entry := cache.entries y mem
  have own : Owned (reads p) (writes p) 8 (y.node, 120) := entry.own
  have object : Owned (reads p) (writes p) 8 (v, 456) := cache.object
  have memX : e.node ∈ (v + 408#64) :: e.node :: z.nodes := .tail _ (.head _)
  have memL : v + 408#64 ∈ (v + 408#64) :: e.node :: z.nodes := .head _
  have ltX := CacheShape.bucket_lt cache.some e.key
  have ltY := CacheShape.bucket_lt cache.some y.key
  have placeX : Owned (reads p) (writes p) 8
      (z.array + BitVec.ofNat 64 (8 * z.bucketOf e.key), 8) := zone.place ltX
  have placeY : Owned (reads p) (writes p) 8
      (z.array + BitVec.ofNat 64 (8 * z.bucketOf y.key), 8) := zone.place ltY
  have offX := zone.away memX ltX
  have offX2 := zone.away memX ltY
  have offL := zone.away memL ltX
  have offL2 := zone.away memL ltY
  have gap := zone.between differ ltY ltX
  have few := cache.few
  have bucket_part {i : Nat} (lt : i < z.count) :
      Part (bucketCell z.array i) (z.array, 8 * z.count) := part_slice (by omega)
  have offYX : Apart (e.node, 8) (y.node, 120) :=
    (cache.new_apart lone mem).mono (.head (by omega))
  have offYL : Apart (v + 408#64, 8) (y.node, 120) :=
    (cache.cell_off (CacheShape.range_mem mem)).mono
      (part_slice (o := 408) (by omega))
  have offXV : Apart (e.node, 8) (v, 456) :=
    (cache.cell_off (CacheShape.cell_mem (CacheShape.lone_cell
      (List.mem_append_right _ lone)))).symm.mono (.head (by omega))
  have far : ∀ f ∈ z.ranges v, Apart (r 4 - 88#64, 32) f := fun f mem =>
    (now.spread.apart site.stackTaken (fun g inside => (site.off g inside).symm) f
      mem).symm.mono (show Part (r 4 - 88#64, 32) (r 4 - 4360#64, 4368) by region)
  have offV := far _ (.head _)
  have offY : Apart (r 4 - 88#64, 32) (y.node, 120) := cache.node_off mem far
  have offE : Apart (r 4 - 88#64, 32) (e.node, 120) :=
    cache.pooled.off (CacheShape.cell_mem (CacheShape.lone_cell (List.mem_append_right _ lone)))
      (cache.off_pool far)
  have offB := (cache.array_off far).mono_right (bucket_part ltX)
  have offB2 := (cache.array_off far).mono_right (bucket_part ltY)
  have key : OutPointAt (user p) (y.node + 8#64) y.key out := by
    have part : Part (y.node + 8#64, 36) (y.node, 120) := by region
    exact entry.key.copied (p := user p) (changes_copy changes (by
      simpa using ⟨offYX.mono_right part, offYL.mono_right part⟩))
  have k0 : readLE out (v + 368#64) 8 = z.k0 := Eq.trans (by x_fact) cache.k0
  have k1 : readLE out (v + 376#64) 8 = z.k1 := Eq.trans (by x_fact) cache.k1
  have array : readLE out (v + 392#64) 8 = z.array := Eq.trans (by x_fact) cache.array
  have count : readLE out (v + 400#64) 8 = BitVec.ofNat 64 z.count :=
    Eq.trans (by x_fact) cache.count
  have setting := now.frame.setting.frozen still
  have u3 := now.frame.u3
  have u4 := now.frame.u4
  have u12 := now.frame.u12
  have q3 : w 3 = v + 368#64 := (kept 3 (by decide)).trans u3
  have q4 : w 4 = r 4 - 56#64 := (kept 4 (by decide)).trans u4
  have q12 : w 12 = e.node := (kept 12 (by decide)).trans u12
  have keep := setting.host.keep
  have guard := setting.host.guard
  have guardFixed := setting.host.guardFixed
  have code' := setting.code .insertNode
  have host := setting.host
  have code := setting.code
  replace changes := fun _ : Unit => changes
  clear now cache zone still setting
  x_run code' 223
  x_run code'
  have push : Changes [(r 4 - 64#64, 8)] out
      (storeLE 8 out (r 4 + 18446744073709551552#64) 6957716#64) := by region
  have ret : readLE (storeLE 8 out (r 4 + 18446744073709551552#64) 6957716#64)
      (r 4 + 18446744073709551552#64) 8 = 6957716#64 := by x_fact
  generalize storeLE 8 out (r 4 + 18446744073709551552#64) 6957716#64 = mid
    at push ret code code' ⊢
  have under : Part (r 4 - 64#64, 8) (r 4 - 88#64, 32) := by region
  have key1 := key.copied (p := user p) (changes_copy push (List.forall_mem_singleton.mpr
    ((offY.mono under).mono_right (show Part (y.node + 8#64, 36) (y.node, 120) by region))))
  refine leads_after (leads_outPointHash (o := y.key) host code
    ⟨?link, ?df, ?stack, ?top, ?txid, ?bytes, ?vout, ?apart⟩) keep
    fun q g1 fin top1 kept1 df1 changes1 answer same1 => ?back
  case link => simp only [↓readPut]; rw [ret]; x_side
  case df => x_fact
  case stack => simp only [↓readPut, subLiteral]; region
  case top => simp only [↓readPut]; region
  case txid => simp only [↓readPut]; region
  case bytes => simp only [↓readPut]; exact key1.txid
  case vout =>
    have wide := entry.key.vout
    rw [BitVec.add_assoc] at wide
    simp only [↓readPut]
    have same : readLE out (y.node + 40#64) 4 = readLE heap (y.node + 40#64) 4 := by
      have part : Part (y.node + 40#64, 4) (y.node, 120) := by region
      exact read_copied (changes_copy (changes ()) (by
        simpa using ⟨offYX.mono_right part, offYL.mono_right part⟩))
    rw [same, show y.node + 40#64 = y.node + (8#64 + 32#64) from rfl, wide]
    exact narrow_wide _
  case apart => simp only [↓readPut, subLiteral]; region
  try simp only [↓readPut, addLiterals, subLiteral, BitVec.add_assoc] at top1 changes1 answer
  simp only [↓readPut, readMemory]
  rw [show r 4 + 18446744073709551528#64 = r 4 - 88#64 by bv_omega] at changes1
  have total : Changes [(r 4 - 88#64, 32)] out fin :=
    (show Changes [(r 4 - 88#64, 32)] out mid from
      push.parts (List.forall_mem_singleton.mpr ⟨_, .head _, under⟩)).trans
      (changes1.parts (List.forall_mem_singleton.mpr ⟨_, .head _, .head (by omega)⟩))
  have q3' : q 3 = v + 368#64 := (kept1 3 (by decide)).trans (by simp only [↓readPut]; try exact q3)
  have q5' : q 5 = BitVec.ofNat 64 (8 * z.bucketOf e.key) :=
    (kept1 5 (by decide)).trans (by simp only [↓readPut]; try exact w5)
  have q12' : q 12 = e.node := (kept1 12 (by decide)).trans (by simp only [↓readPut]; try exact q12)
  have q13' : q 13 = z.array :=
    (kept1 13 (by decide)).trans (by simp only [↓readPut]; try exact w13)
  have q14' : q 14 = BitVec.ofNat 64 z.count :=
    (kept1 14 (by decide)).trans (by simp only [↓readPut])
  have q15' : q 15 = u 15 := (kept1 15 (by decide)).trans (by simp only [↓readPut])
  have q4' : q 4 = u 4 := by rw [top1, u4]; bv_omega
  have q0' : q 0 = outPointHash z.k0 z.k1 y.key := answer
  have array' : readLE fin (v + 392#64) 8 = z.array :=
    (read_copied (changes_copy total (List.forall_mem_singleton.mpr
      (offV.mono_right (show Part (v + 392#64, 8) (v, 456) by region))))).trans array
  have nonzero : ¬BitVec.ofNat 64 z.count = 0#64 := fun zero => by
    have := congrArg BitVec.toNat zero
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show z.count < 2 ^ 64 by omega)] at this
    exact absurd this (by simp; omega)
  have rem : outPointHash z.k0 z.k1 y.key % BitVec.ofNat 64 z.count =
      BitVec.ofNat 64 (z.bucketOf y.key) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_umod, BitVec.toNat_ofNat, BitVec.toNat_ofNat, CacheShape.bucketOf,
      Nat.mod_eq_of_lt (show z.count < 2 ^ 64 by omega), Nat.mod_eq_of_lt
        (show (outPointHash z.k0 z.k1 y.key).toNat % z.count < 2 ^ 64 by
          have := Nat.mod_lt (outPointHash z.k0 z.k1 y.key).toNat (show 0 < z.count by omega)
          omega)]
  have index := shift_three (z.bucketOf y.key)
  have code'' := (code.frozen same1) .insertNode
  x_run code'' 237
  rw [rem]
  have placeY' : Owned (reads p) (writes p) 8
      (z.array + BitVec.ofNat 64 (z.bucketOf y.key) <<< 3, 8) := index.symm ▸ placeY
  x_run code'' 108
  rw [index]
  refine leads_pause (known := fun last => Changes [bucketCell z.array (z.bucketOf e.key),
      bucketCell z.array (z.bucketOf y.key), (r 4 - 88#64, 32)] out last ∧
    readLE last e.node 8 = y.node ∧ readLE last (v + 408#64) 8 = e.node ∧
    bucketWord last z.array (z.bucketOf e.key) = v + 408#64 ∧
    bucketWord last z.array (z.bucketOf y.key) = e.node) ?known ?_
  case known =>
    have stores : Changes [bucketCell z.array (z.bucketOf e.key),
        bucketCell z.array (z.bucketOf y.key)] fin
        (storeLE 8 (storeLE 8 fin (z.array + BitVec.ofNat 64 (8 * z.bucketOf y.key)) e.node)
          (z.array + BitVec.ofNat 64 (8 * z.bucketOf e.key)) (v + 408#64)) := by
      simp only [bucketCell]; region
    have both := (total.parts (qs := [bucketCell z.array (z.bucketOf e.key),
        bucketCell z.array (z.bucketOf y.key), (r 4 - 88#64, 32)])
        (List.forall_mem_singleton.mpr ⟨_, .tail _ (.tail _ (.head _)), .refl⟩)).trans
      (stores.parts (qs := [bucketCell z.array (z.bucketOf e.key),
        bucketCell z.array (z.bucketOf y.key), (r 4 - 88#64, 32)])
        (List.forall_mem_cons.mpr ⟨⟨_, .head _, .refl⟩,
          List.forall_mem_singleton.mpr ⟨_, .tail _ (.head _), .refl⟩⟩))
    refine ⟨both, ?_, ?_, ?_, ?_⟩
    · x_fact
    · x_fact
    · simp only [bucketWord]
      x_fact
      simp only [BitVec.ushiftRight_zero, BitVec.setWidth_eq]
    · simp only [bucketWord]
      x_fact
      simp only [BitVec.ushiftRight_zero, BitVec.setWidth_eq]
  rintro last ⟨more, link', first', here, head⟩
  refine reached ⟨?_, link', first', here, head, ?_, ?_⟩
  · exact ((changes ()).parts (fun a mem => ⟨a, List.mem_append_left _ mem, .refl⟩)).trans
      (more.parts (fun a mem => ⟨a, List.mem_append_right [(e.node, 8), (v + 408#64, 8)] mem,
        .refl⟩))
  · intro i mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl
    · simp only [↓readPut]; exact u3.symm
    · simp only [↓readPut]; rw [u4]; bv_omega
    · simp only [↓readPut]; exact u12.symm
    · simp only [↓readPut]; try exact q15'
  · x_fact

set_option maxRecDepth 65536 in
/-- The bucket has no entry. -/
theorem insertEmpty (site : InsertNodeSite p lib H v s e fs r m)
    (now : InsertReady p lib H fs v s e r m z c u heap)
    (empty : bucketWord heap z.array (z.bucketOf e.key) = 0#64) :
    Leads p lib ⟨coreAMD64InsertNodeBase + 74#64, u, g, heap, fs⟩
      (Reached (coreAMD64InsertNodeBase + 108#64) fs
        (InsertTied p lib H fs v s e r m z c heap)) := by
  have cache := now.cache
  have extra : z.extra = [e.range] := now.same.2.2.2.2.trans site.extra
  have lone : e.range ∈ z.extra := extra ▸ .head _
  obtain ⟨name, mine, others, row⟩ := cache.new_row lone
  have zone := cache.link_zone now.entry.own lone fun zero => site.setting.host.null zero.2
  have lt := CacheShape.bucket_lt cache.some e.key
  have place : Owned (reads p) (writes p) 8
      (z.array + BitVec.ofNat 64 (8 * z.bucketOf e.key), 8) := zone.place lt
  have ownX : Owned (reads p) (writes p) 8 (e.node, 8) := zone.own e.node (by simp)
  have ownL : Owned (reads p) (writes p) 8 (v + 408#64, 8) := zone.own _ (.head _)
  have offX := zone.away (y := e.node) (by simp) lt
  have offL := zone.away (.head _) lt
  have offLX := zone.two (.head _) (.tail _ (.head _)) fun eq =>
    (List.nodup_cons.mp zone.once).1 (eq ▸ .head _)
  have object : Owned (reads p) (writes p) 8 (v, 456) := cache.object
  have array := cache.array
  have chain := row.chain
  have finish := fun out w => now.front (out := out) (w := w) site ⟨mine, others⟩ row (mine ▸ empty)
  have lead := fun y w out f => insert_lead (y := y) (w := w) (out := out) (g := f) site now
  have live (y : Entry) (mem : y ∈ z.entries) : y.node ≠ 0#64 :=
    zone.live _ (.tail _ (.tail _ (List.mem_map_of_mem mem)))
  have u3 := now.frame.u3
  have u4 := now.frame.u4
  have u12 := now.frame.u12
  have df := now.frame.df
  have u5 := now.u5
  have code' := now.frame.setting.code .insertNode
  have start := fun (fin : Memory) (still : Frozen (user p) heap fin) =>
    now.frame.setting.frozen still
  replace now := fun _ : Unit => now
  have word : readLE heap (z.array + BitVec.ofNat 64 (8 * z.bucketOf e.key)) 8 = 0#64 := empty
  have index := shift_three (z.bucketOf e.key)
  x_run code' 82
  rw [index]
  x_run code' 95
  x_run code' 203
  refine leads_pause (known := fun out => Changes [(e.node, 8), (v + 408#64, 8)] heap out ∧
    readLE out e.node 8 = readLE heap (v + 408#64) 8 ∧ readLE out (v + 408#64) 8 = e.node)
    ⟨by region, by x_fact, by x_fact⟩ ?_
  rintro out ⟨changes, link, first⟩
  have still : Frozen (user p) heap out := changes_frozen (p := user p) changes
    (by simpa using ⟨ownX.write, ownL.write⟩)
  have code' := (start out still).code .insertNode
  cases order : z.entries with
  | nil =>
    simp only [CacheShape.nodes, order, List.map_nil] at chain finish
    have head : readLE heap (v + 408#64) 8 = 0#64 := chain
    rw [head]
    x_run code' 108
    x_run code' 108
    refine leads_pause (known := fun last => Changes [bucketCell z.array (z.bucketOf e.key)] out
        last ∧ readLE last e.node 8 = 0#64 ∧ readLE last (v + 408#64) 8 = e.node ∧
      bucketWord last z.array (z.bucketOf e.key) = v + 408#64) ?known ?_
    case known =>
      refine ⟨by simp only [bucketCell]; region, ?_, ?_, ?_⟩
      · x_fact
      · x_fact
      · simp only [bucketWord]
        x_fact
        simp only [BitVec.ushiftRight_zero, BitVec.setWidth_eq]
    rintro last ⟨more, link', first', here⟩
    refine reached (finish last _ (((changes.parts (fun a mem => ⟨a, List.mem_append_left _ mem,
      .refl⟩)).trans (more.parts (fun a mem => ⟨a,
        List.mem_append_right [(e.node, 8), (v + 408#64, 8)] mem, .refl⟩))).mono ?_)
      (link'.trans head.symm) first' (mine ▸ here) (by simp) ?kept ?df)
    case df => x_fact
    case kept =>
      intro i mem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl
      all_goals simp only [↓readPut]
      exacts [u3.symm, u4.symm, u12.symm]
    simp [placeCells, mine]
  | cons y ys =>
    simp only [CacheShape.nodes, order, List.map_cons] at chain finish
    have head : readLE heap (v + 408#64) 8 = y.node := chain.1
    rw [head]
    have some := live y (order ▸ .head _)
    x_run code' 205
    rw [ite_eq_right some]
    have inside : y ∈ z.entries := order ▸ .head _
    have nameY := others y inside
    have led := row.leader (a := y.node) (by simp [CacheShape.nodes, order])
    simp only [nameY] at led
    have differ : z.bucketOf y.key ≠ z.bucketOf e.key := fun eq =>
      zone.live _ (.head _) (led.symm.trans ((congrArg _ eq).trans empty))
    have sk : Frozen (user p) heap out := still
    refine (lead y _ out _ inside changes sk (link.trans head) first ?kept ?df ?w2 ?w5 ?w13
      differ).bind fun t hold => ?_
    case kept =>
      intro i mem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl
      all_goals simp only [↓readPut]
      exacts [u3.symm, u4.symm, u12.symm]
    case df => x_fact
    case w2 => simp only [↓readPut]
    case w5 => simp only [↓readPut]
    case w13 => simp only [↓readPut]
    obtain ⟨at_, fsb, more, link', first', here, front, keptq, forward⟩ := hold
    obtain ⟨_, q, f', fin, fsb'⟩ := t
    change fsb' = fs at fsb
    subst at_ fsb'
    refine reached (finish fin q (more.mono ?_) (link'.trans head.symm) first' (mine ▸ here) ?_
      keptq forward)
    · simp [placeCells, mine, nameY]
    · simpa [nameY] using front

end BtcLean.Impl.ISA.X86.Chain
