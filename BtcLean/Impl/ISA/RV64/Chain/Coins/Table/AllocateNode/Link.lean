import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.AllocateNode.Ready
import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.ListHook
import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.PoolRefill
import BtcLean.Impl.ISA.RV64.Chain.Reached

/-!
# The list of chunks for a node of a coin cache

Checked claims:

* `nodeLink`: the function asks for a node of the list of chunks and puts the new chunk into it.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {P a b cell : Word} {o : OutPoint}
  {cells free free' : List (Word × Nat)} {rest : Word × Nat}
  {links chunks : List (Word × Nat)} {r u : Nat → Word} {m heap : Memory}

set_option maxRecDepth 65536 in
/-- The new chunk `b` gets into the list of chunks. -/
theorem nodeLink (site : NodeSite p lib H P a o cells free rest links chunks cell r m)
    (frame : NodeFrame p lib H cell (poolIdle P free rest links) 5 r u m heap) (u8 : u 8 = P)
    (pooled : PoolHeld p H P cells free' (b, 262144) links ((b, 262144) :: chunks) heap)
    (first : readLE heap (P + 184#64) 8 = b)
    (last : readLE heap (P + 192#64) 8 = b + 262144#64) (new : Unused H m (b, 262144)) :
    Leads p lib ⟨coreRV64AllocateNodeBase + 220#64, u, heap⟩
      (Reached (coreRV64AllocateNodeBase + 180#64) fun w out =>
        NodeReady p lib H P cells free rest links chunks cell (b, 262144) r w m out) := by
  have taken := site.stackTaken
  have stack := site.stack
  have off := site.stackOff _ (.head _)
  obtain ⟨setting, u2, kept, u18, u9, s1, s8, s9, s18, sg, since⟩ := id frame
  have object := pooled.object
  have room : ∃ k, H.room heap (k + units 24) := by
    obtain ⟨k, all⟩ := site.room
    exact ⟨k, since.room _ (by rwa [Nat.add_assoc])⟩
  replace frame := fun _ : Unit => frame
  have heaps := setting.heaps
  obtain ⟨-, -, -, guard, guardFixed, keep, _⟩ := id setting.host
  have low : Part (r 2 - 48#64 - 4096#64, 4096) (r 2 - 4144#64, 4144) := by region
  obtain ⟨y, tail⟩ : ∃ y, readLE heap (P + 16#64) 8 = y := ⟨_, rfl⟩
  obtain ⟨own, mine, gap, inside⟩ := pooled.last tail
  have tail0 := tail
  have code' := setting.code .allocateNode
  rv_run code' 180
  rv_heap (leads_new (n := 24) heaps) with q mid same keeps grant
  rename_i still top
  obtain ⟨g, q10⟩ : ∃ g, q 10 = g := ⟨_, rfl⟩
  rw [q10] at grant
  have node := grant_owned grant
  have copy := keeps_copy keeps pooled.taken (by simpa using off.mono low)
  have first : readLE mid (P + 184#64) 8 = b :=
    (read_copied (copy_slice copy (o := 184) (k := 8) (by omega))).trans first
  have last : readLE mid (P + 192#64) 8 = b + 262144#64 :=
    (read_copied (copy_slice copy (o := 192) (k := 8) (by omega))).trans last
  have tail : readLE mid (P + 16#64) 8 = y :=
    (read_copied (copy_slice copy (o := 16) (k := 8) (by omega))).trans tail
  have apart := (unused_grant grant).apart pooled.taken
  have linked := setting.code
  rv_run code' 180
  have sum : P + 8#64 + 8#64 = P + 16#64 := by
    rw [BitVec.add_assoc]
    rfl
  have tail' : readLE (Btcd.RiscV.storeLE 8 mid (g + 16#64) b) (P + 16#64) 8 = y := by
    rv_fact
  rv_call (leads_listHook (q := y) (l := P + 16#64) linked) with w out changes1 back
  rename_i kept' top'
  have apart' : Apart (g, 24) (P + 184#64, 16) := apart.mono_right
      (part_slice (o := 184) (by omega))
  have first' : readLE out (P + 184#64) 8 = b := by rv_fact
  have last' : readLE out (P + 192#64) 8 = b + 262144#64 := by rv_fact
  have old : Changes [(g, 24), (y, 8), (P + 8#64, 24)] mid out := by rv_fact
  clear changes1 first last
  rv_run code' 180
  refine leads_pause (known := fun fin => Changes [(g, 24), (y, 8), (P + 8#64, 24)] mid fin ∧
    readLE fin (P + 184#64) 8 = b ∧ readLE fin (P + 192#64) 8 = b + 262144#64 ∧
    readLE fin (P + 16#64) 8 = g) ?_ ?_
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> rv_fact
  rintro fin ⟨changes, first, last, tail⟩
  have middle : Part (P + 8#64, 24) (P, 200) := part_slice (o := 8) (by omega)
  have stackOff : ∀ f ∈ poolParts P links ((b, 262144) :: chunks),
      Apart (r 2 - 4144#64, 4144) f := fun f mem => by
    rcases List.mem_cons.mp (List.perm_middle (l₁ := (P, 200) :: links) |>.mem_iff.mp mem)
      with rfl | mem
    · exact (new.apart taken).symm
    · exact site.stackOff f mem
  obtain ⟨linked, step, same2, fresh⟩ := pooled.linked
    (fun f mem => (stackOff f mem).mono low) grant tail0 changes tail
  have frame48 : Part (r 2 - 48#64, 48) (r 2 - 4144#64, 4144) := by region
  have away : Apart (y, 8) (r 2 - 48#64, 48) := by
    obtain ⟨c, mem, part⟩ := inside
    rcases List.mem_cons.mp mem with rfl | mem
    · exact (((off.mono frame48).mono_right middle).mono_right part).symm
    · exact (((site.stackOff c (by simp [poolParts, mem])).mono frame48).mono_right part).symm
  refine reached ⟨(frame ()).after taken (same.trans same2) step ?_ ?_ ?_, ?_, ?_, by simp,
    ⟨_, _, _, ⟨linked, first, last⟩, spread_refill new (fresh.since since)⟩, .inr new⟩
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨((off.mono frame48).mono_right middle).symm, away, by region⟩
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    refine ⟨.inl ⟨(P, 200), by simp [poolIdle], middle⟩, .inl ?_, .inl ⟨_, .head _, low⟩⟩
    obtain ⟨c, mem, part⟩ := inside
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨(P, 200), by simp [poolIdle], part.trans middle⟩
    · exact ⟨c, by simp [poolIdle, mem], part⟩
  · rv_keeps
  · rv_fact
  · rv_fact

end BtcLean.Impl.ISA.RV64.Chain
