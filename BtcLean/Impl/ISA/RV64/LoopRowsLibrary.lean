import BtcLean.Impl.ISA.RV64.GoRuntimeAlloc
import BtcLean.Impl.ISA.RV64.LongSupplies

/-!
  # The library also moves the table of a stack on RV64

  A P2WSH script can start with more than 1,000 items. Then a function of btcd appends a row to
  a full table, and the runtime must move the table.

  Checked claims:
  * The library that meets all contracts of the loop also moves such a table.
  * Every new row costs at most 128 bytes of the heap of the model.
-/

namespace BtcLean.Impl.ISA.RV64.Runtime

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.RV64.Method (RowPrice)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

variable {own : Library} {p : Permissions} {A : GoBump writerAssert}

/-- The runtime of the model appends a row to a full table, and it doubles the table. -/
theorem grows_rows (u : Usable p A) (d : Nat) : GrowsRows p (library own p A) A.strict d := by
  intro n I start s e size old _ large small type _ _ _ _ room
  have count : (s.regs 12).toNat = n := by
    rw [old, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have twice : 2 * s.regs 12 = word (2 * n) := by
    rw [old]
    exact (BitVec.ofNat_mul 2 n).symm
  have eq : plan A s = some (24 * (2 * n), ret s (A.top s.mem) (word (n + 1)) (word (2 * n))
      (A.take s.mem (24 * (2 * n)) fun i => s.mem (s.regs 10 + word i))) := by
    rw [plan_grow e.pc type, count, size, twice, show 48 * n = 24 * (2 * n) by omega]
  obtain ⟨lined, read, write, fresh, live, bytes, effect⟩ :=
    take_spec (sp := s.regs 2) (rs := [(s.regs 2 + 8, 40)]) u (room (2 * n) le_rfl)
      fun i => s.mem (s.regs 10 + word i)
  exact answerTake u eq (room (2 * n) le_rfl) ⟨⟨rfl, rfl, rfl⟩, rfl, 2 * n, rfl, ⟨by omega,
    ⟨read, write, fresh, live⟩, lined, fun i lt => bytes i (by omega)⟩, effect.grown, effect.kept⟩

/-- One row costs at most 128 bytes of a bump allocator, because the table never grows by less
than a quarter. -/
theorem row_price (A : GoBump writerAssert) : RowPrice A.strict 128 := by
  have charge (n : Nat) : A.strict.charge n = 8 * ((n + 7) / 8) := rfl
  exact ⟨fun n cap large low high => by rw [charge]; omega, fun k => by rw [charge]; omega⟩

/-- The runtime serves a witness with any number of items that a transaction can have. -/
theorem long_supplies (u : Usable p A) {need d size : Nat} (deep : 496 + d ≤ need)
    (few : size < 2 ^ 28) : Loop.LongSupplies p (library own p A) A.strict need d 128 size :=
  ⟨grows_rows u d, row_price A, deep, few⟩

end BtcLean.Impl.ISA.RV64.Runtime
