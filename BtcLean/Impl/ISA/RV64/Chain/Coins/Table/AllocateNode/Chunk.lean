import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.AllocateNode.Frame
import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.PoolGrow
import BtcLean.Impl.ISA.RV64.Chain.OneRange
import BtcLean.Impl.ISA.RV64.Chain.Reached

/-!
# A new chunk for a node of a coin cache

Checked claims:

* `nodeChunk`: the function asks for a chunk of 256 KiB and stores its bounds.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {P a cell : Word} {o : OutPoint}
  {cells free free' : List (Word × Nat)} {rest rest' : Word × Nat}
  {links chunks : List (Word × Nat)} {r u : Nat → Word} {m heap : Memory}

set_option maxRecDepth 65536 in
/-- The pool has a new chunk `b`, which is not in its list yet. -/
theorem nodeChunk (site : NodeSite p lib H P a o cells free rest links chunks cell r m)
    (frame : NodeFrame p lib H cell (poolIdle P free rest links) 0 r u m heap) (u8 : u 8 = P)
    (pooled : PoolHeld p H P cells free' rest' links chunks heap) :
    Leads p lib ⟨coreRV64AllocateNodeBase + 200#64, u, heap⟩
      (Reached (coreRV64AllocateNodeBase + 220#64) fun w out =>
        NodeFrame p lib H cell (poolIdle P free rest links) 5 r w m out ∧ w 8 = P ∧ ∃ b,
          PoolHeld p H P cells free' (b, 262144) links ((b, 262144) :: chunks) out ∧
          readLE out (P + 184#64) 8 = b ∧ readLE out (P + 192#64) 8 = b + 262144#64 ∧
          Unused H m (b, 262144)) := by
  have taken := site.stackTaken
  have stack := site.stack
  have off := site.stackOff _ (.head _)
  obtain ⟨setting, u2, kept, u18, u9, s1, s8, s9, s18, sg, since⟩ := id frame
  have object := pooled.object
  have size := pooled.size
  have room : ∃ k, H.room heap (k + units 262144) := by
    obtain ⟨k, all⟩ := site.room
    exact ⟨k + 1, since.room _ all⟩
  replace frame := fun _ : Unit => frame
  have start := fun _ : Unit => setting
  have aligned := setting.aligned
  obtain ⟨-, -, -, guard, guardFixed, keep, _⟩ := id setting.host
  have code' := setting.code .allocateNode
  rv_run code' 220
  rv_heap (leads_newAligned (n := 262144) aligned) with q mid same keeps grant
  rename_i still top
  obtain ⟨b, q10⟩ : ∃ b, q 10 = b := ⟨_, rfl⟩
  rw [q10] at grant
  have low : Part (r 2 - 48#64 - 4096#64, 4096) (r 2 - 4144#64, 4144) := by region
  have size : readLE mid P 8 = 262144#64 := (read_copied (copy_head
    (keeps_copy keeps pooled.taken (by simpa using off.mono low)) (by omega))).trans size
  rv_run code' 220
  refine leads_pause (known := fun out => Changes [(P + 184#64, 16)] mid out ∧
    readLE out (P + 184#64) 8 = b ∧ readLE out (P + 192#64) 8 = b + 262144#64) ?_ ?_
  · refine ⟨?_, ?_, ?_⟩ <;> rv_fact
  rintro out ⟨changes, first, last⟩
  have one := Since.grant grant
  have bounds : Part (P + 184#64, 16) (P, 200) := part_slice (o := 184) (by omega)
  have two := one_since changes (taken_part (one.owned pooled.taken) bounds)
  have step : Since H [] [(P + 184#64, 16), (r 2 - 48#64 - 4096#64, 4096)] 5 heap out :=
    (one.parts (by simp [Part.refl])).trans two (by simp) (by simp [Part.refl])
  have own := grant_owned grant
  have new := unused_grant grant
  have same2 : Frozen p mid out := one_frozen changes (al := 8) (by region)
  have frame48 : Part (r 2 - 48#64, 48) (r 2 - 4144#64, 4144) := by region
  have live := two.blocks b 262144 (by omega) grant.nonzero grant.live (by simp)
  refine reached ⟨(frame ()).after taken (same.trans same2) step ?_ ?_ ?_, ?_, b,
    pooled.chunk step ?_ own live grant.nonzero new, first, last, new.since since⟩
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨((off.mono frame48).mono_right bounds).symm, by region⟩
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨.inl ⟨(P, 200), by simp [poolIdle], bounds⟩, .inl ⟨_, .head _, low⟩⟩
  · rv_keeps
  · rv_fact
  · simp only [Sparing, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true]
    exact ⟨.inl ⟨_, .head _, .refl⟩, .inr fun f mem => (site.stackOff f mem).mono low⟩

end BtcLean.Impl.ISA.RV64.Chain
