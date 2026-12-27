import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.AllocateNode.Holds
import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.AllocateNode.Ready
import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.PoolTake
import BtcLean.Impl.ISA.RV64.Chain.OneRange
import BtcLean.Impl.ISA.RV64.Chain.Reached

/-!
# A node of a coin cache from the end of a chunk

Checked claims:

* `nodeCut`: the function takes the first 120 bytes of the unused end.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {P a cell : Word} {o : OutPoint}
  {cells free : List (Word × Nat)} {rest rest' : Word × Nat} {links chunks : List (Word × Nat)}
  {r u : Nat → Word} {m heap : Memory}

set_option maxRecDepth 65536 in
/-- The unused end is large enough. The function cuts a cell off it. -/
theorem nodeCut (site : NodeSite p lib H P a o cells free rest links chunks cell r m)
    (ready : NodeReady p lib H P cells free rest links chunks cell rest' r u m heap) :
    Leads p lib ⟨coreRV64AllocateNodeBase + 180#64, u, heap⟩
      (Reached (coreRV64AllocateNodeBase + 38#64) fun w out =>
        ∃ x, NodeHolds p lib H P cells free rest links chunks cell x r w m out) := by
  have stack := site.stack
  have off := site.stackOff _ (.head _)
  obtain ⟨⟨setting, u2, kept, u18, u9, s1, s8, s9, s18, sg, since⟩, u8, u10, large,
    ⟨free', links', chunks', pooled, spread⟩, origin⟩ := ready
  obtain ⟨y, n⟩ := rest'
  dsimp only at u10 large
  have object := pooled.object
  obtain ⟨-, -, -, guard, guardFixed, -, _⟩ := id setting.host
  have start := fun _ : Unit => setting
  have code' := setting.code .allocateNode
  rv_run code' 38
  refine leads_pause (known := fun out => Changes [(P + 184#64, 8)] heap out ∧
    readLE out (P + 184#64) 8 = y + 120#64) ⟨by rv_fact, by simp [read_eight]⟩ ?_
  rintro out ⟨changes, now⟩
  have slot : Owned p.readable p.writable 8 (P + 184#64, 8) := by region
  have same := one_frozen changes slot
  have step := one_since changes
    (taken_part pooled.taken (part_slice (o := 184) (k := 8) (by omega)))
  have next := pooled.cut large rfl step (by simp [Sparing, Part.refl]) now
  have total := since.trans step (by simp) (List.forall_mem_singleton.mpr
    (.inl ⟨(P, 200), by simp [poolIdle], part_slice (by omega)⟩))
  have first : Part (y, 120) (y, n) := .head large
  refine reached ⟨y, ⟨(start ()).frozen same, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, total⟩, ?_,
    ⟨_, _, _, _, next, spread⟩, origin.imp (fun ⟨c, mem, part⟩ => ⟨c, mem, first.trans part⟩)
      fun new x hit => new x (first x hit)⟩
  all_goals rv_fact

end BtcLean.Impl.ISA.RV64.Chain
