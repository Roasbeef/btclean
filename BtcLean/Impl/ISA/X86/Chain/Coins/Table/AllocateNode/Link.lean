import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.PoolRefill
import BtcLean.Impl.ISA.RV64.WideFixed
import BtcLean.Impl.ISA.X86.Chain.Coins.Table.AllocateNode.Ready
import BtcLean.Impl.ISA.X86.Chain.Coins.Table.AllocateNode.Site
import BtcLean.Impl.ISA.X86.Chain.Coins.Table.ListHook
import BtcLean.Impl.ISA.X86.Chain.Reached

/-!
# The list of chunks for a node of a coin cache on x86-64

Checked claims:

* `nodeLink`: the function asks for a node of the list of chunks and puts the new chunk into it.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (PoolAt PoolHeld Since Sparing Unused changes_frozen
  changes_parts copy_slice grant_owned keeps_copy one_frozen one_since part_slice poolIdle
  poolParts spread_refill taken_part unused_grant)
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {P a b fs : Word}
  {o : OutPoint} {cells free free' : List (Word × Nat)} {rest : Word × Nat}
  {links chunks : List (Word × Nat)} {r u : Nat → Word} {g : Flags} {m heap : Memory}

set_option maxRecDepth 65536 in
/-- The new chunk `b` gets into the list of chunks. -/
theorem nodeLink (site : NodeSite p lib H P a o cells free rest links chunks fs r m)
    (frame : NodeFrame p lib H P fs (poolIdle P free rest links) 5 r u m heap) (u7 : u 7 = 24#64)
    (pooled : PoolHeld (user p) H P cells free' (b, 262144) links ((b, 262144) :: chunks) heap)
    (first : readLE heap (P + 184#64) 8 = b)
    (last : readLE heap (P + 192#64) 8 = b + 262144#64) (new : Unused H m (b, 262144)) :
    Leads p lib ⟨coreAMD64AllocateNodeBase + 249#64, u, g, heap, fs⟩
      (Reached (coreAMD64AllocateNodeBase + 175#64) fs fun w out =>
        NodeReady p lib H P fs cells free rest links chunks (b, 262144) r w m out) := by
  have taken := site.stackTaken
  have stack := site.stack
  have off := site.stackOff _ (.head _)
  obtain ⟨setting, u3, u4, kept, u5, df, back, s5, s3, sg, since⟩ := id frame
  have object : Owned (reads p) (writes p) 8 (P, 200) := pooled.object
  have room : ∃ k, H.room heap (k + units 24) := by
    obtain ⟨k, all⟩ := site.room
    exact ⟨k, since.room _ (by rwa [Nat.add_assoc])⟩
  replace frame := fun _ : Unit => frame
  have heaps := setting.heaps
  have keep := setting.host.keep
  have guardFixed := setting.host.guardFixed
  have code' := setting.code .allocateNode
  x_run code' 175
  have push : Changes [(r 4 - 48#64, 8)] heap
      (storeLE 8 heap (r 4 + 18446744073709551568#64) 6943374#64) := by region
  have pushStep := one_since (H := H) push (since.owned (taken_part taken (by region)))
  have held := pooled.through (F := []) pushStep.plain (by simp) fun q mem => .inr fun f fmem => by
    rw [List.mem_singleton.mp mem]
    have apart : Apart (r 4 - 4152#64, 4160) f := by
      rcases List.mem_cons.mp (List.perm_middle (l₁ := (P, 200) :: links) |>.mem_iff.mp fmem)
        with rfl | old
      · exact (new.apart taken).symm
      · exact site.stackOff f old
    exact apart.mono (by region)
  have first' : readLE (storeLE 8 heap (r 4 + 18446744073709551568#64) 6943374#64)
      (P + 184#64) 8 = b := by
    rw [← first]
    exact push.read (by region)
  have last' : readLE (storeLE 8 heap (r 4 + 18446744073709551568#64) 6943374#64)
      (P + 192#64) 8 = b + 262144#64 := by
    rw [← last]
    exact push.read (by region)
  have room' : ∃ k, H.room (storeLE 8 heap (r 4 + 18446744073709551568#64) 6943374#64)
      (k + units 24) := by
    obtain ⟨k, all⟩ := room
    exact ⟨k, pushStep.room _ all⟩
  obtain ⟨y, tail⟩ : ∃ y, readLE (storeLE 8 heap (r 4 + 18446744073709551568#64) 6943374#64)
      (P + 16#64) 8 = y := ⟨_, rfl⟩
  obtain ⟨own, mine, gap, inside⟩ := held.last tail
  x_heap (leads_new (n := 24) heaps (room := room')) with q mid same keeps grant
  rename_i kept1 forward top
  replace top : q 4 = r 4 - 40#64 := by rw [top]; bv_omega
  obtain ⟨g', q0⟩ : ∃ g', q 0 = g' := ⟨_, rfl⟩
  rw [q0] at grant
  rw [show r 4 + 18446744073709547472#64 = r 4 - 4144#64 by bv_omega] at grant keeps
  have low : Part (r 4 - 4144#64, 4096) (r 4 - 4152#64, 4152) := by region
  have gapZ : Apart (r 4 - 4144#64, 4096) (P, 200) := off.mono (by region)
  have node : Owned (reads p) (writes p) 8 (g', 24) := grant_owned grant
  have copy := keeps_copy keeps held.taken (by simpa using gapZ)
  have first'' : readLE mid (P + 184#64) 8 = b :=
    (read_copied (copy_slice copy (o := 184) (k := 8) (by omega))).trans first'
  have last'' : readLE mid (P + 192#64) 8 = b + 262144#64 :=
    (read_copied (copy_slice copy (o := 192) (k := 8) (by omega))).trans last'
  have tail'' : readLE mid (P + 16#64) 8 = y :=
    (read_copied (copy_slice copy (o := 16) (k := 8) (by omega))).trans tail
  have apart := (unused_grant grant).apart held.taken
  have linked := setting.code
  clear df
  x_run code' 175
  have changes2 : Changes [(g' + 16#64, 8), (r 4 - 48#64, 8)] mid
      (storeLE 8 (storeLE 8 mid (g' + 16#64) b) (r 4 + 18446744073709551568#64)
        6943397#64) := by region
  have tail3 : readLE (storeLE 8 (storeLE 8 mid (g' + 16#64) b)
      (r 4 + 18446744073709551568#64) 6943397#64) (P + 16#64) 8 = y := by
    rw [← tail'']
    refine changes2.read ?_
    have := apart.symm.mono_right (show Part (g' + 16#64, 8) (g', 24) by region)
    region
  have pushSlot : H.Owned (storeLE 8 heap (r 4 + 18446744073709551568#64) 6943374#64)
      (r 4 - 48#64) 8 := pushStep.owned (since.owned (taken_part taken (by region)))
  have gAway : Apart (r 4 - 48#64, 8) (g', 24) := ((unused_grant grant).apart pushSlot).symm
  have yAway : Apart (r 4 - 48#64, 8) (y, 8) := by
    obtain ⟨c, mem, part⟩ := inside
    have slot : Part (r 4 - 48#64, 8) (r 4 - 4152#64, 4160) := by region
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ((off.mono slot).mono_right (part_slice (o := 8) (by omega))).mono_right part
    · exact ((site.stackOff c (by simp [poolParts, mem])).mono slot).mono_right part
  have backs : ∀ x ∈ [(g', 16), (y, 8), (P + 16#64, 8)], Apart (r 4 - 48#64, 8) x := by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    refine ⟨gAway.mono_right (.head (by omega)), yAway, ?_⟩
    exact (off.mono (show Part (r 4 - 48#64, 8) (r 4 - 4152#64, 4160) by region)).mono_right
      (part_slice (o := 16) (by omega))
  x_call (leads_listHook (q := y) (l := P + 16#64) (code := linked)
    (place := by simp only [↓readPut, BitVec.add_assoc, addLiterals]) (last := tail3)
    (back := by
      simp only [↓readPut]
      rw [show r 4 + 18446744073709551568#64 = r 4 - 48#64 by bv_omega]
      exact backs)) with w out changes1 inserted
  rename_i kept2 forward2 top2
  replace top2 : w 4 = r 4 - 40#64 := by rw [top2]; bv_omega
  have w3 : w 3 = P := by x_fact
  have both : Changes [(g' + 16#64, 8), (r 4 - 48#64, 8), (g', 16), (y, 8), (P + 16#64, 8)]
      mid out := (changes2.mono (by simp)).trans (changes1.mono (by simp))
  have gapG := apart.mono_right (part_slice (a := P) (n := 200) (o := 184) (k := 16) (by omega))
  have gapS := off.mono (show Part (r 4 - 48#64, 8) (r 4 - 4152#64, 4160) by region)
  have first3 : readLE out (P + 184#64) 8 = b := (both.read (by region)).trans first''
  have last3 : readLE out (P + 192#64) 8 = b + 262144#64 := (both.read (by region)).trans last''
  clear forward
  x_run code' 175
  refine leads_pause (known := fun fin => Changes [(P + 24#64, 8)] out fin ∧
    readLE fin (P + 184#64) 8 = b ∧ readLE fin (P + 192#64) 8 = b + 262144#64 ∧
    readLE fin (P + 16#64) 8 = g') ?_ ?_
  · refine ⟨by region, ?_, ?_, ?_⟩ <;> x_fact
  rintro fin ⟨changes, first4, last4, tail4⟩
  let parts : List (Word × Nat) := [(g' + 16#64, 8), (r 4 - 48#64, 8), (g', 16), (y, 8),
    (P + 16#64, 8), (P + 24#64, 8)]
  have middle : Part (P + 8#64, 24) (P, 200) := part_slice (o := 8) (by omega)
  have all : Changes [(g', 24), (r 4 - 48#64, 8), (y, 8), (P + 8#64, 24)] mid fin := by
    refine changes_parts ((both.mono (qs := parts) (by simp [parts])).trans
      (changes.mono (qs := parts) (by simp [parts]))) ?_
    simp only [parts, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true]
    exact ⟨⟨_, .head _, by region⟩, ⟨_, .tail _ (.head _), .refl⟩,
      ⟨_, .head _, .head (by omega)⟩, ⟨_, .tail _ (.tail _ (.head _)), .refl⟩,
      ⟨_, .tail _ (.tail _ (.tail _ (.head _))), by region⟩,
      ⟨_, .tail _ (.tail _ (.tail _ (.head _))), by region⟩⟩
  have one := Since.grant grant
  have fresh := unused_grant grant
  have owned : ∀ q ∈ [(g', 24), (r 4 - 48#64, 8), (y, 8), (P + 8#64, 24)],
      H.Owned mid q.1 q.2 := by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨Heap.block_owned grant.live, one.owned pushSlot, one.owned mine,
      one.owned (taken_part held.taken middle)⟩
  have two := Since.changes (H := H) all owned
  have step := (one.parts (T := [(r 4 - 4144#64, 4096), (r 4 - 48#64, 8), (y, 8),
    (P + 8#64, 24)]) (by simp [Part.refl])).trans two (by simp) (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨.inr fresh, .inl ⟨_, .tail _ (.head _), .refl⟩,
      .inl ⟨_, .tail _ (.tail _ (.head _)), .refl⟩,
      .inl ⟨_, .tail _ (.tail _ (.tail _ (.head _))), .refl⟩⟩)
  have zPool : ∀ f ∈ poolParts P links ((b, 262144) :: chunks), Apart (r 4 - 4152#64, 4160) f :=
    fun f fmem => by
      rcases List.mem_cons.mp (List.perm_middle (l₁ := (P, 200) :: links) |>.mem_iff.mp fmem)
        with rfl | old
      · exact (new.apart taken).symm
      · exact site.stackOff f old
  have live := two.blocks g' 24 (by omega) grant.nonzero grant.live (by simp)
  have linked' := held.link step (by
    simp only [Sparing, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true]
    refine ⟨.inr fun f fmem => (zPool f fmem).mono (by region),
      .inr fun f fmem => (zPool f fmem).mono (by region), .inl ?_, .inl ⟨_, .head _, .refl⟩⟩
    obtain ⟨c, mem, part⟩ := inside
    refine ⟨c, List.mem_append_left _ ?_, part⟩
    rcases List.mem_cons.mp mem with rfl | mem
    · exact .head _
    · exact .tail _ (.tail _ mem)) node live grant.nonzero fresh tail4
  have total := (pushStep.parts (T := [(r 4 - 4144#64, 4096), (r 4 - 48#64, 8), (y, 8),
    (P + 8#64, 24)]) (by simp [Part.refl])).trans step (by simp) (by simp [Part.refl])
  have samePush := one_frozen (p := user p) push
    (show Owned (reads p) (writes p) 1 (r 4 - 48#64, 8) by region)
  have writable : ∀ q ∈ [(g', 24), (r 4 - 48#64, 8), (y, 8), (P + 8#64, 24)],
      RV64.Span (writes p) q.1 q.2 := by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨node.write, by region, own.write, by region⟩
  have frozen := (samePush.trans same).trans (changes_frozen (p := user p) all writable)
  have frame48 : Part (r 4 - 40#64, 48) (r 4 - 4152#64, 4160) := by region
  have yClear : Apart (y, 8) (r 4 - 40#64, 48) := by
    obtain ⟨c, mem, part⟩ := inside
    rcases List.mem_cons.mp mem with rfl | mem
    · exact (((off.mono frame48).mono_right (part_slice (o := 8) (by omega))).mono_right
        part).symm
    · exact (((site.stackOff c (by simp [poolParts, mem])).mono frame48).mono_right part).symm
  have whole : Since H [] ((r 4 - 4152#64, 4152) :: poolIdle P free rest links) 5 m
      (storeLE 8 heap (r 4 + 18446744073709551568#64) 6943374#64) :=
    since.trans pushStep (by simp) (List.forall_mem_singleton.mpr
      (.inl ⟨_, .head _, by region⟩))
  have after := (frame ()).after taken frozen total (w := put w 0 b) (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by region, by region, yClear,
      ((off.mono frame48).mono_right (part_slice (o := 8) (by omega))).symm⟩) (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    refine ⟨.inl ⟨_, .head _, low⟩, .inl ⟨_, .head _, by region⟩, .inl ?_,
      .inl ⟨(P, 200), by simp [poolIdle], middle⟩⟩
    obtain ⟨c, mem, part⟩ := inside
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨(P, 200), by simp [poolIdle], part.trans middle⟩
    · exact ⟨c, by simp [poolIdle, mem], part⟩) (by x_keeps) (by x_fact)
  refine reached { after with
    since := after.since.less (by decide)
    u0 := by x_fact
    large := by dsimp only; omega
    pooled := ⟨free', (g', 24) :: links, (b, 262144) :: chunks, ⟨linked', first4, last4⟩,
      spread_refill new (fresh.since whole)⟩
    origin := .inr new }

end BtcLean.Impl.ISA.X86.Chain
