import BtcLean.Impl.ISA.RV64.Access
import BtcLean.Impl.ISA.LegacySerializerImages

/-!
  # The RV64 doubleword load-reserved with acquire ordering

  One hart executes on aligned, reservable RAM without interference.
  Instruction decoding keeps the LR.D.AQ identity. No supported operation
  tests a reservation. The pinned Sail check treats the reservation hook
  and the memory read separately from the ordinary non-reservable profile.

  Checked claims:
  * Opcode 0x2f admits exactly the 1,024 register pairs for LR.D.AQ.
  * The actual writer assertion uses that encoding with x10 and x5.
  * The checked access reads a natural doubleword and leaves memory intact.
-/

namespace BtcLean.Impl.ISA.RV64

open BtcLean.Impl.Btcd.RiscV BtcLean.Impl.ISA.SpendImages

/-- The acquire word combines the five-bit register fields with
fixed operation, ordering, zero second source and width fields. -/
def acquireWord (rs rd : Nat) : Nat := 0x1400302f + rs * 32768 + rd * 128

/-- The decoder preserves all source and destination choices, including x0. -/
theorem decode_acquire (rs rd : Nat) (src : rs < 32) (dst : rd < 32) :
    decode32 (acquireWord rs rd) = some (.lrDaq rd rs) := by
  unfold acquireWord
  rw [decode32_atomic _ (by omega), ite_eq_left (by omega)]
  congr 2 <;> omega

/-- Every accepted 0x2f instruction is one of these exact words.
Other orderings, widths, second sources, SC and AMO all fail. -/
theorem atomic_only {w : Nat} {op : Instruction} (opcode : w % 128 = 0x2f)
    (decoded : decode32 w = some op) :
    ∃ rs rd, rs < 32 ∧ rd < 32 ∧ w = acquireWord rs rd ∧ op = .lrDaq rd rs := by
  rw [decode32_atomic _ opcode] at decoded
  split at decoded
  · refine ⟨w / 32768 % 32, w / 128 % 32, by omega, by omega, ?_, (Option.some.inj decoded).symm⟩
    unfold acquireWord
    omega
  contradiction

/-- The live writer lookup acquires the cache pointer into x5 from x10. -/
theorem writer_acquire :
    imageWord btcdRV64DoubleHashRaw 108 4 = acquireWord 10 5 ∧
    decodeAt btcdRV64DoubleHashRaw 108 = some (.lrDaq 5 10, 4) := by
  decide +kernel

/-- A checked load-reserved has exactly the aligned eight-byte read
obligation and the stated single-hart integer and memory effects. -/
theorem acquire_effect (s : State) (p : Permissions) (rs rd : Nat) :
    Allowed p s.regs (.lrDaq rd rs) = DataAccess p.readable (reg s.regs rs) 8 ∧
    execute (.lrDaq rd rs) 4 s =
      { s with pc := s.pc + 4, regs := put s.regs rd (readLE s.mem (reg s.regs rs) 8) } :=
  ⟨rfl, rfl⟩

end BtcLean.Impl.ISA.RV64
