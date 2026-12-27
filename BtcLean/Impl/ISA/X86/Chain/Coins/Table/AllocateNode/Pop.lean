import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.PoolTake
import BtcLean.Impl.ISA.RV64.WideFixed
import BtcLean.Impl.ISA.X86.Chain.Coins.Table.AllocateNode.Holds
import BtcLean.Impl.ISA.X86.Chain.Coins.Table.AllocateNode.Site
import BtcLean.Impl.ISA.X86.Chain.Reached

/-!
# A node of a coin cache from the list of free cells on x86-64

Checked claims:

* `nodeStart`: the function has saved its registers and has loaded the pool.
* `nodePop`: if there is a free cell, the function takes it.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (PoolAt Since Sparing headOf mem_cells one_frozen one_since
  part_slice poolIdle poolParts taken_part)
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {P a fs : Word} {o : OutPoint}
  {cells free : List (Word × Nat)} {rest : Word × Nat} {links chunks : List (Word × Nat)}
  {r u : Nat → Word} {f g : Flags} {m heap : Memory}

/-- Changes of the stack leave the pool alone. -/
theorem NodeSite.pool_stack (site : NodeSite p lib H P a o cells free rest links chunks fs r m)
    (step : Since H [] [(r 4 - 4152#64, 4152)] 0 m heap) :
    PoolAt (user p) H P cells free rest links chunks heap :=
  site.pooled.through (F := []) step.plain (by simp) fun q mem => by
    rw [List.mem_singleton.mp mem]
    exact .inr fun f mem => (site.stackOff f mem).mono (.head (by omega))

set_option maxRecDepth 65536 in
/-- The entry of the function. -/
theorem nodeStart (site : NodeSite p lib H P a o cells free rest links chunks fs r m) :
    Leads p lib ⟨coreAMD64AllocateNodeBase, r, f, m, fs⟩
      (Reached (coreAMD64AllocateNodeBase + 28#64) fs fun u heap =>
        NodeFrame p lib H P fs [] 0 r u m heap ∧
          PoolAt (user p) H P cells free rest links chunks heap) := by
  have taken := site.stackTaken
  have after {out : Memory} := @NodeSite.pool_stack _ _ _ _ _ _ _ _ _ _ _ _ _ _ out site
  obtain ⟨setting, link, df, stack, top, -, owner, -, pool, arg, -, key, point, -, pooled,
    stackOff, -, -, zero, one, two, -⟩ := site
  have object : Shown (reads p) 8 (P, 200) := pooled.object.toShown
  have off := stackOff _ (.head _)
  have guard := setting.host.guard
  have guardFixed := setting.host.guardFixed
  have start := fun _ : Unit => setting
  have code' := setting.code .allocateNode
  x_run code' 28
  refine leads_pause (known := fun out => Changes [(r 4 - 4152#64, 4152)] m out ∧
    readLE out (r 4) 8 = readLE m (r 4) 8 ∧ readLE out (r 4 - 8#64) 8 = r 5 ∧
    readLE out (r 4 - 16#64) 8 = r 3 ∧
    readLE out (r 4 - 32#64) 8 = readLE out (fs + 40#64) 8) ?_ ?_
  · refine ⟨by region, ?_, ?_, ?_, ?_⟩ <;> x_fact
  rintro out ⟨changes, back, s5, s3, sg⟩
  have same := one_frozen (p := user p) changes stack
  have since := one_since (H := H) changes (taken_part taken (.head (by omega)))
  refine reached ⟨⟨(start ()).frozen same, ?_, ?_, ?_, ?_, ?_, back, s5, s3, sg, since⟩,
    after since⟩
  all_goals x_fact

set_option maxRecDepth 65536 in
/-- A cell of 120 bytes is free. The function takes the first one. -/
theorem nodePop {y : Word} (site : NodeSite p lib H P a o cells free rest links chunks fs r m)
    (frame : NodeFrame p lib H P fs [] 0 r u m heap) (u0 : u 0 = y)
    (head : readLE heap (P + 152#64) 8 = y)
    (pooled : PoolAt (user p) H P cells free rest links chunks heap) (some : y ≠ 0#64) :
    Leads p lib ⟨coreAMD64AllocateNodeBase + 40#64, u, g, heap, fs⟩
      (Reached (coreAMD64AllocateNodeBase + 50#64) fs fun w out =>
        ∃ x, NodeHolds p lib H P fs cells free rest links chunks x r w m out) := by
  have stack := site.stack
  have off := site.stackOff _ (.head _)
  obtain ⟨setting, u3, u4, kept, u5, df, back, s5, s3, sg, since⟩ := frame
  have object : Owned (reads p) (writes p) 8 (P, 200) := pooled.object
  obtain ⟨xs, list⟩ := pooled.first (i := 15) (by omega) head some
  have mem : (y, 120) ∈ free := mem_cells.mp (by rw [list]; exact .head _)
  have own := (pooled.cell (c := (y, 120)) (by simp [mem])).1
  have shown : Shown (reads p) 8 (y, 120) := own.toShown
  have gap := pooled.beside (c := (y, 120)) (by simp [mem]) _ (.head _)
  have start := fun _ : Unit => setting
  have code' := setting.code .allocateNode
  x_run code' 50
  refine leads_pause (known := fun out => Changes [(P + 152#64, 8)] heap out ∧
    readLE out (P + 152#64) 8 = readLE heap y 8) ⟨by region, by x_fact⟩ ?_
  rintro out ⟨changes, now⟩
  have slot : Owned (reads p) (writes p) 8 (P + 152#64, 8) := by region
  have same := one_frozen (p := user p) changes slot
  have step := one_since (H := H) changes
    (taken_part pooled.taken (part_slice (o := 152) (k := 8) (by omega)))
  have next := (pooled.pop (i := 15) (by omega) head some step (by simp [Sparing, Part.refl])
    now).2
  have wide : Since H [] ((r 4 - 4152#64, 4152) :: poolIdle P free rest links) 0 m heap :=
    since.parts (by simp [Part.refl])
  have total := wide.trans step (by simp) (List.forall_mem_singleton.mpr
    (.inl ⟨(P, 200), by simp [poolIdle], part_slice (by omega)⟩))
  have start' := fun _ : Unit => (start ()).frozen same
  have back' : readLE out (r 4) 8 = readLE m (r 4) 8 := by
    rw [← back]
    exact (changes.read (a := r 4) (n := 8) (by region))
  have s5' : readLE out (r 4 - 8#64) 8 = r 5 := by
    rw [← s5]
    exact (changes.read (a := r 4 - 8#64) (n := 8) (by region))
  have s3' : readLE out (r 4 - 16#64) 8 = r 3 := by
    rw [← s3]
    exact (changes.read (a := r 4 - 16#64) (n := 8) (by region))
  have sg' : readLE out (r 4 - 32#64) 8 = readLE out (fs + 40#64) 8 := by
    rw [changes.read (a := r 4 - 32#64) (n := 8) (by region), sg]
    exact (Frozen.read same setting.host.guardFixed).symm
  refine reached ⟨y, ⟨⟨start' (), ?_, ?_, ?_, ?_, ?_, back', s5', s3', sg',
    total.less (by omega)⟩, ?_, ⟨_, _, _, _, next, .refl⟩,
    .inl ⟨(y, 120), by simp [poolIdle, mem], .refl⟩⟩⟩
  all_goals x_fact

end BtcLean.Impl.ISA.X86.Chain
