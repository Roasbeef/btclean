import BtcLean.Impl.ISA.RV64.Reflect.WideRun
import BtcLean.Impl.ISA.RV64.WideFixed
import BtcLean.Impl.ISA.X86.GoRipemd160.BlockRun
import BtcLean.Impl.ISA.X86.Wide.Services

/-!
  # The code and the tables of btcd's RIPEMD-160 block function on x86-64

  Checked claims:
  * Both stay in memory after changes of the bytes that the program may write.
-/

namespace BtcLean.Impl.ISA.X86.GoRipemd160

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open BtcLean.Impl.ISA.Symbolic
open RV64.GoRipemd160 (tableEntries)
open BtcLean.Impl.ISA.Reflect (nth)
open Wide

variable {p : Permissions} {m heap : Memory}

/-- The four tables as a memory range. -/
abbrev tables : Word × Nat := (BitVec.ofNat 64 tablesBase, 2560)

/-- The code of the block function and its tables are in memory. -/
structure BlockData (p : Permissions) (m : Memory) : Prop where
  /-- The code is loaded. -/
  code : blockCode.Loaded (user p) m
  /-- The tables can be read. -/
  table : Shown (reads p) 1 tables
  /-- They are never written. -/
  tableFixed : Fixed (writes p) tables
  /-- The entries of the tables. -/
  tableValue : ∀ i < 320, readLE m (tables.1 + BitVec.ofNat 64 (8 * i)) 8 =
    BitVec.ofNat 64 (nth 0 i tableEntries)

/-- The data stays in memory after changes of writable bytes. -/
theorem BlockData.frozen (h : BlockData p m) (keep : Frozen (user p) m heap) :
    BlockData p heap :=
  { h with
    code := h.code.frozen keep
    tableValue := fun i lt => by
      rw [keep.part (p := user p) h.tableFixed (by omega)]
      exact h.tableValue i lt }

end BtcLean.Impl.ISA.X86.GoRipemd160
