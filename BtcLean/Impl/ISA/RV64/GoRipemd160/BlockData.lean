import BtcLean.Impl.ISA.RV64.GoRipemd160.BlockRun
import BtcLean.Impl.ISA.RV64.WideFixed

/-!
  # The code and the tables of btcd's RIPEMD-160 block function on RV64

  Checked claims:
  * Both stay in memory after changes of the bytes that the program may write.
-/

namespace BtcLean.Impl.ISA.RV64.GoRipemd160

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Reflect
open BtcLean.Impl.ISA.Symbolic
open Wide (Frozen)

variable {p : Permissions} {m heap : Memory}

/-- The four tables as a memory range. -/
abbrev tables : Word × Nat := (BitVec.ofNat 64 tablesBase, 2560)

/-- The code of the block function and its tables are in memory. -/
structure BlockData (p : Permissions) (m : Memory) : Prop where
  /-- The code is loaded. -/
  code : blockCode.Loaded p m
  /-- The tables can be read. -/
  table : Shown p.readable 8 tables
  /-- They are never written. -/
  tableFixed : Fixed p.writable tables
  /-- The entries of the tables. -/
  tableValue : ∀ i < 320, readLE m (tables.1 + BitVec.ofNat 64 (8 * i)) 8 =
    BitVec.ofNat 64 (nth 0 i tableEntries)

/-- The data stays in memory after changes of writable bytes. -/
theorem BlockData.frozen (h : BlockData p m) (keep : Frozen p m heap) : BlockData p heap :=
  { h with
    code := ⟨keep.mapped h.code.1 h.code.2, h.code.2⟩
    tableValue := fun i lt => by
      rw [keep.part h.tableFixed (by omega)]
      exact h.tableValue i lt }

end BtcLean.Impl.ISA.RV64.GoRipemd160
