import BtcLean.Impl.ISA.RV64.Reflect.WideRun
import BtcLean.Impl.ISA.RV64.WideFixed
import BtcLean.Impl.ISA.X86.GoSha256.BlockRun
import BtcLean.Impl.ISA.X86.Wide.Services

/-!
  # The code and the constants of btcd's SHA-256 block function on x86-64

  Checked claims:
  * Both stay in memory after changes of the bytes that the program may write.
-/

namespace BtcLean.Impl.ISA.X86.GoSha256

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open BtcLean.Impl.ISA.Symbolic
open Wide

variable {p : Permissions} {m heap : Memory}

/-- The round constants as a memory range. -/
abbrev constants : Word × Nat := (BitVec.ofNat 64 constantsBase, 256)

/-- The code of the block function and the round constants are in memory. -/
structure BlockData (p : Permissions) (m : Memory) : Prop where
  /-- The code is loaded. -/
  code : blockCode.Loaded (user p) m
  /-- The round constants can be read. -/
  table : Shown (reads p) 1 constants
  /-- They are never written. -/
  tableFixed : Fixed (writes p) constants
  /-- The values of the round constants. -/
  tableValue : ∀ i < 64, (readLE m (constants.1 + BitVec.ofNat 64 (4 * i)) 4).truncate 32 =
    BtcLean.Sha256.roundConstants[i]!.toBitVec

/-- The data stays in memory after changes of writable bytes. -/
theorem BlockData.frozen (h : BlockData p m) (keep : Frozen (user p) m heap) :
    BlockData p heap :=
  { h with
    code := h.code.frozen keep
    tableValue := fun i lt => by
      rw [keep.part (p := user p) h.tableFixed (by omega)]
      exact h.tableValue i lt }

end BtcLean.Impl.ISA.X86.GoSha256
