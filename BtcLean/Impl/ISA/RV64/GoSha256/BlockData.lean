import BtcLean.Impl.ISA.RV64.GoSha256.BlockChecks
import BtcLean.Impl.ISA.RV64.WideFixed

/-!
  # The code and the constants of btcd's SHA-256 block function on RV64

  Checked claims:
  * Both stay in memory after changes of the bytes that the program may write.
-/

namespace BtcLean.Impl.ISA.RV64.GoSha256

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide (Frozen)

variable {p : Permissions} {m heap : Memory}

/-- The round constants as a memory range. -/
abbrev constants : Word × Nat := (BitVec.ofNat 64 constantsBase, 256)

/-- The code of the block function and the round constants are in memory. -/
structure BlockData (p : Permissions) (m : Memory) : Prop where
  /-- The code is loaded. -/
  code : blockCode.Loaded p m
  /-- The round constants can be read. -/
  table : Shown p.readable 8 constants
  /-- They are never written. -/
  tableFixed : Fixed p.writable constants
  /-- The values of the round constants. -/
  tableValue : ∀ i < 64, (readLE m (constants.1 + BitVec.ofNat 64 (4 * i)) 4).truncate 32 =
    BtcLean.Sha256.roundConstants[i]!.toBitVec

/-- The data stays in memory after changes of writable bytes. -/
theorem BlockData.frozen (h : BlockData p m) (keep : Frozen p m heap) : BlockData p heap :=
  { h with
    code := ⟨keep.mapped h.code.1 h.code.2, h.code.2⟩
    tableValue := fun i lt => by
      rw [keep.part h.tableFixed (by omega)]
      exact h.tableValue i lt }

end BtcLean.Impl.ISA.RV64.GoSha256
