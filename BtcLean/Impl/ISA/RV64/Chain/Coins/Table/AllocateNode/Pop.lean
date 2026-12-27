import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.AllocateNode.Holds
import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.PoolTake
import BtcLean.Impl.ISA.RV64.Chain.OneRange
import BtcLean.Impl.ISA.RV64.Chain.Reached

/-!
# A node of a coin cache from the list of free cells

Checked claims:

* `nodeStart`: the function has saved its registers and has loaded the first free cell.
* `nodePop`: if there is one, the function takes it.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {P a cell : Word} {o : OutPoint}
  {cells free : List (Word × Nat)} {rest : Word × Nat} {links chunks : List (Word × Nat)}
  {r u : Nat → Word} {m heap : Memory}

/-- Changes of the stack leave the pool alone. -/
theorem NodeSite.pool_stack (site : NodeSite p lib H P a o cells free rest links chunks cell r m)
    (step : Since H [] [(r 2 - 4144#64, 4144)] 0 m heap) :
    PoolAt p H P cells free rest links chunks heap :=
  site.pooled.through (F := []) step.plain (by simp) fun q mem => by
    rw [List.mem_singleton.mp mem]
    exact .inr site.stackOff

set_option maxRecDepth 65536 in
/-- The entry of the function. -/
theorem nodeStart (site : NodeSite p lib H P a o cells free rest links chunks cell r m) :
    Leads p lib ⟨coreRV64AllocateNodeBase, r, m⟩
      (Reached (coreRV64AllocateNodeBase + 32#64) fun u heap =>
        NodeFrame p lib H cell [] 0 r u m heap ∧ u 8 = P ∧
          u 10 = readLE heap (P + 152#64) 8 ∧
          PoolAt p H P cells free rest links chunks heap) := by
  have taken := site.stackTaken
  have after {out : Memory} := @NodeSite.pool_stack _ _ _ _ _ _ _ _ _ _ _ _ _ _ out site
  obtain ⟨setting, link, stack, -, owner, -, pool, arg, -, key, point, -, pooled, stackOff, -, -,
    zero, one, two, -⟩ := site
  have object := pooled.object
  have off := stackOff _ (.head _)
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, _⟩ := id setting.host
  have start := fun _ : Unit => setting
  have code' := setting.code .allocateNode
  rv_run code' 32
  refine leads_pause (known := fun out => Changes [(r 2 - 4144#64, 4144)] m out ∧
    readLE out (r 2 - 8#64) 8 = r 1 ∧ readLE out (r 2 - 16#64) 8 = r 8 ∧
    readLE out (r 2 - 24#64) 8 = r 9 ∧ readLE out (r 2 - 32#64) 8 = r 18 ∧
    readLE out (r 2 - 40#64) 8 = readLE out cell 8) ?_ ?_
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rv_fact
  rintro out ⟨changes, s1, s8, s9, s18, sg⟩
  have same := one_frozen changes stack
  have since := one_since changes taken
  refine reached ⟨⟨(start ()).frozen same, ?_, ?_, ?_, ?_, s1, s8, s9, s18, sg, since⟩, ?_, ?_,
    after since⟩
  all_goals rv_fact

set_option maxRecDepth 65536 in
/-- A cell of 120 bytes is free. The function takes the first one. -/
theorem nodePop (site : NodeSite p lib H P a o cells free rest links chunks cell r m)
    (frame : NodeFrame p lib H cell [] 0 r u m heap) (u8 : u 8 = P)
    (u10 : u 10 = readLE heap (P + 152#64) 8)
    (pooled : PoolAt p H P cells free rest links chunks heap) (some : u 10 ≠ 0#64) :
    Leads p lib ⟨coreRV64AllocateNodeBase + 34#64, u, heap⟩
      (Reached (coreRV64AllocateNodeBase + 38#64) fun w out =>
        ∃ x, NodeHolds p lib H P cells free rest links chunks cell x r w m out) := by
  have stack := site.stack
  have off := site.stackOff _ (.head _)
  obtain ⟨setting, u2, kept, u18, u9, s1, s8, s9, s18, sg, since⟩ := frame
  have object := pooled.object
  obtain ⟨y, eq⟩ : ∃ y, u 10 = y := ⟨_, rfl⟩
  rw [eq] at some u10
  have u10 := u10.symm
  obtain ⟨xs, list⟩ := pooled.first (i := 15) (by omega) u10 some
  have mem : (y, 120) ∈ free := mem_cells.mp (by rw [list]; exact .head _)
  have own := (pooled.cell (c := (y, 120)) (by simp [mem])).1
  have gap := pooled.beside (c := (y, 120)) (by simp [mem]) _ (.head _)
  obtain ⟨-, -, -, guard, guardFixed, -, _⟩ := id setting.host
  have start := fun _ : Unit => setting
  have code' := setting.code .allocateNode
  rv_run code' 38
  refine leads_pause (known := fun out => Changes [headOf P 15] heap out ∧
    readLE out (headOf P 15).1 8 = readLE heap y 8) ⟨by rv_fact, by simp [read_eight]⟩ ?_
  rintro out ⟨changes, now⟩
  have slot : Owned p.readable p.writable 8 (P + 152#64, 8) := by region
  have same := one_frozen changes slot
  have step := one_since changes
    (taken_part pooled.taken (part_slice (o := 152) (k := 8) (by omega)))
  have next := (pooled.pop (i := 15) (by omega) u10 some step (by simp [Sparing, Part.refl]) now).2
  have wide : Since H [] ((r 2 - 4144#64, 4144) :: poolIdle P free rest links) 0 m heap :=
    since.parts (by simp [Part.refl])
  have total := wide.trans step (by simp) (List.forall_mem_singleton.mpr
    (.inl ⟨(P, 200), by simp [poolIdle], part_slice (by omega)⟩))
  refine reached ⟨y, ⟨(start ()).frozen same, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    total.less (by omega)⟩, ?_, ⟨_, _, _, _, next, .refl⟩,
    .inl ⟨(y, 120), by simp [poolIdle, mem], .refl⟩⟩
  all_goals rv_fact

end BtcLean.Impl.ISA.RV64.Chain
