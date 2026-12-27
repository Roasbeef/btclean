import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.PoolTake
import BtcLean.Impl.ISA.RV64.WideFixed
import BtcLean.Impl.ISA.X86.Chain.Coins.Table.AllocateNode.Holds
import BtcLean.Impl.ISA.X86.Chain.Coins.Table.AllocateNode.Ready
import BtcLean.Impl.ISA.X86.Chain.Coins.Table.AllocateNode.Site
import BtcLean.Impl.ISA.X86.Chain.Reached

/-!
# A node of a coin cache from the end of a chunk on x86-64

Checked claims:

* `nodeCut`: the function takes the first 120 bytes of the unused end.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (PoolAt Since Sparing one_frozen one_since part_slice poolIdle
  taken_part)
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {P a fs : Word} {o : OutPoint}
  {cells free : List (Word × Nat)} {rest rest' : Word × Nat} {links chunks : List (Word × Nat)}
  {r u : Nat → Word} {g : Flags} {m heap : Memory}

set_option maxRecDepth 65536 in
/-- The unused end is large enough. The function cuts a cell off it. -/
theorem nodeCut (site : NodeSite p lib H P a o cells free rest links chunks fs r m)
    (ready : NodeReady p lib H P fs cells free rest links chunks rest' r u m heap) :
    Leads p lib ⟨coreAMD64AllocateNodeBase + 175#64, u, g, heap, fs⟩
      (Reached (coreAMD64AllocateNodeBase + 50#64) fs fun w out =>
        ∃ x, NodeHolds p lib H P fs cells free rest links chunks x r w m out) := by
  have stack := site.stack
  have off := site.stackOff _ (.head _)
  obtain ⟨⟨setting, u3, u4, kept, u5, df, back, s5, s3, sg, since⟩, u0, large,
    ⟨free', links', chunks', pooled, spread⟩, origin⟩ := ready
  obtain ⟨y, n⟩ := rest'
  dsimp only at u0 large
  have object : Owned (reads p) (writes p) 8 (P, 200) := pooled.object
  have guardFixed := setting.host.guardFixed
  have start := fun _ : Unit => setting
  have code' := setting.code .allocateNode
  x_run code' 50
  refine leads_pause (known := fun out => Changes [(P + 184#64, 8)] heap out ∧
    readLE out (P + 184#64) 8 = y + 120#64) ⟨by region, by x_fact⟩ ?_
  rintro out ⟨changes, now⟩
  have slot : Owned (reads p) (writes p) 8 (P + 184#64, 8) := by region
  have same := one_frozen (p := user p) changes slot
  have step := one_since (H := H) changes
    (taken_part pooled.taken (part_slice (o := 184) (k := 8) (by omega)))
  have next := pooled.cut large rfl step (by simp [Sparing, Part.refl]) now
  have total := since.trans step (by simp) (List.forall_mem_singleton.mpr
    (.inl ⟨(P, 200), by simp [poolIdle], part_slice (by omega)⟩))
  have first : Part (y, 120) (y, n) := .head large
  have back' : readLE out (r 4) 8 = readLE m (r 4) 8 :=
    (changes.read (a := r 4) (n := 8) (by region)).trans back
  have s5' : readLE out (r 4 - 8#64) 8 = r 5 :=
    (changes.read (a := r 4 - 8#64) (n := 8) (by region)).trans s5
  have s3' : readLE out (r 4 - 16#64) 8 = r 3 :=
    (changes.read (a := r 4 - 16#64) (n := 8) (by region)).trans s3
  have sg' : readLE out (r 4 - 32#64) 8 = readLE out (fs + 40#64) 8 :=
    ((changes.read (a := r 4 - 32#64) (n := 8) (by region)).trans sg).trans
      (Frozen.read same guardFixed).symm
  have start' := fun _ : Unit => (start ()).frozen same
  refine reached ⟨y, ⟨⟨start' (), ?_, ?_, ?_, ?_, ?_, back', s5', s3', sg', total⟩, ?_,
    ⟨_, _, _, _, next, spread⟩, origin.imp (fun ⟨c, mem, part⟩ => ⟨c, mem, first.trans part⟩)
      fun new x hit => new x (first x hit)⟩⟩
  all_goals x_fact

end BtcLean.Impl.ISA.X86.Chain
