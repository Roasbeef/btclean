import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.PoolRefill
import BtcLean.Impl.ISA.RV64.WideFixed
import BtcLean.Impl.ISA.X86.Chain.Coins.Table.AllocateNode.Frame
import BtcLean.Impl.ISA.X86.Chain.Coins.Table.AllocateNode.Site
import BtcLean.Impl.ISA.X86.Chain.Reached

/-!
# A new chunk for a node of a coin cache on x86-64

Checked claims:

* `nodeChunk`: the function asks for a chunk of 256 KiB and stores its bounds.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (PoolHeld Since Unused copy_head keeps_copy one_frozen one_since
  part_slice poolIdle poolParts taken_part)
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {P a fs : Word} {o : OutPoint}
  {cells free free' : List (Word × Nat)} {rest rest' : Word × Nat}
  {links chunks : List (Word × Nat)} {r u : Nat → Word} {g : Flags} {m heap : Memory}

set_option maxRecDepth 65536 in
/-- The pool has a new chunk `b`, which is not in its list yet. -/
theorem nodeChunk (site : NodeSite p lib H P a o cells free rest links chunks fs r m)
    (frame : NodeFrame p lib H P fs (poolIdle P free rest links) 0 r u m heap)
    (pooled : PoolHeld (user p) H P cells free' rest' links chunks heap) :
    Leads p lib ⟨coreAMD64AllocateNodeBase + 214#64, u, g, heap, fs⟩
      (Reached (coreAMD64AllocateNodeBase + 249#64) fs fun w out =>
        NodeFrame p lib H P fs (poolIdle P free rest links) 5 r w m out ∧ w 7 = 24#64 ∧ ∃ b,
          PoolHeld (user p) H P cells free' (b, 262144) links ((b, 262144) :: chunks) out ∧
          readLE out (P + 184#64) 8 = b ∧ readLE out (P + 192#64) 8 = b + 262144#64 ∧
          Unused H m (b, 262144)) := by
  have taken := site.stackTaken
  have stack := site.stack
  have off := site.stackOff _ (.head _)
  obtain ⟨setting, u3, u4, kept, u5, df, back, s5, s3, sg, since⟩ := id frame
  have object : Owned (reads p) (writes p) 8 (P, 200) := pooled.object
  have size := pooled.size
  replace frame := fun _ : Unit => frame
  have start := fun _ : Unit => setting
  have aligned := setting.aligned
  have keep := setting.host.keep
  have guardFixed := setting.host.guardFixed
  have code' := setting.code .allocateNode
  x_run code' 249
  have push : Changes [(r 4 - 48#64, 8)] heap
      (storeLE 8 heap (r 4 + 18446744073709551568#64) 6943347#64) := by region
  have pushStep := one_since (H := H) push (since.owned (taken_part taken (by region)))
  have held := pooled.through (F := []) pushStep.plain (by simp) fun q mem => .inr fun f fmem => by
    rw [List.mem_singleton.mp mem]
    exact (site.stackOff f fmem).mono (by region)
  have room : ∃ k, H.room (storeLE 8 heap (r 4 + 18446744073709551568#64) 6943347#64)
      (k + units 262144) := by
    obtain ⟨k, all⟩ := site.room
    exact ⟨k + 1, pushStep.room _ (since.room _ all)⟩
  x_heap (leads_newAligned (n := 262144) aligned (room := room)) with q mid same keeps grant
  rename_i kept1 forward top
  obtain ⟨b, q0⟩ : ∃ b, q 0 = b := ⟨_, rfl⟩
  rw [q0] at grant
  have low : Part (r 4 - 4144#64, 4096) (r 4 - 4152#64, 4152) := by region
  have gap : Apart (r 4 - 4144#64, 4096) (P, 200) := off.mono (by region)
  rw [show r 4 + 18446744073709547472#64 = r 4 - 4144#64 by bv_omega] at grant keeps
  have size' : readLE mid P 8 = 262144#64 :=
    (read_copied (copy_head (keeps_copy keeps held.taken (by simpa using gap))
      (by omega))).trans held.size
  replace top : q 4 = r 4 - 40#64 := by rw [top]; bv_omega
  clear df
  x_run code' 249
  refine leads_pause (known := fun out => Changes [(P + 184#64, 16)] mid out ∧
    readLE out (P + 184#64) 8 = b ∧ readLE out (P + 192#64) 8 = b + 262144#64) ?_ ?_
  · refine ⟨?_, ?_, ?_⟩ <;> x_fact
  rintro out ⟨changes, first, last⟩
  have bounds : Part (P + 184#64, 16) (P, 200) := part_slice (o := 184) (by omega)
  obtain ⟨held', step, same2, new⟩ := held.chunked
    (fun f mem => (site.stackOff f mem).mono (show Part (r 4 - 4144#64, 4096)
      (r 4 - 4152#64, 4160) by region)) grant changes
  have samePush := one_frozen (p := user p) push
    (show Owned (reads p) (writes p) 1 (r 4 - 48#64, 8) by region)
  have total := (pushStep.parts (show ∀ q ∈ [(r 4 - 48#64, 8)],
      ∃ c ∈ [(r 4 - 48#64, 8), (P + 184#64, 16), (r 4 - 4144#64, 4096)], Part q c by
    simp [Part.refl])).trans step (by simp) (by simp [Part.refl])
  have whole : Since H [] ((r 4 - 4152#64, 4152) :: poolIdle P free rest links) 0 m
      (storeLE 8 heap (r 4 + 18446744073709551568#64) 6943347#64) :=
    since.trans pushStep (by simp) (List.forall_mem_singleton.mpr
      (.inl ⟨_, .head _, by region⟩))
  have frame48 : Part (r 4 - 40#64, 48) (r 4 - 4152#64, 4160) := by region
  refine reached ⟨(frame ()).after taken ((samePush.trans same).trans same2) total ?_ ?_ ?_ ?_, ?_,
    b, held', first, last, new.since whole⟩
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by region, ((off.mono frame48).mono_right bounds).symm, by region⟩
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨.inl ⟨_, .head _, by region⟩, .inl ⟨(P, 200), by simp [poolIdle], bounds⟩,
      .inl ⟨_, .head _, low⟩⟩
  · x_keeps
  · x_fact
  · x_fact

end BtcLean.Impl.ISA.X86.Chain
