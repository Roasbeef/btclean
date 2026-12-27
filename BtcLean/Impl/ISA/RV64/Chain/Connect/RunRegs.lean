import BtcLean.Impl.ISA.RV64.Chain.OutsideCalls

/-!
# The registers of `ConnectBlock` in the loop over the transactions

The addresses of the arguments and the index of the transaction stay in registers during a round.

Checked claims:

* `kept_call`: a call keeps the registers of a round.
* `RunRegs.after`: the registers after code that leaves them alone.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word)
open Wide

variable {r u w : Nat → Word} {a : Word} {i : Nat}

/-- The registers that the function needs during one round. -/
abbrev runKept : List Nat := [2, 3, 4, 8, 9, 21, 24, 26]

/-- The registers that the function needs at the end of a round. The register for the index has
another use there. -/
abbrev lateKept : List Nat := [2, 3, 4, 8, 9, 24, 26]

/-- A call keeps the registers of a round. -/
theorem kept_call (top : w 2 = u 2) (saved : Keeps CoreSha.saved w u) : Keeps runKept w u := by
  rv_keeps

/-- It keeps the registers at the end of a round. -/
theorem late_call (top : w 2 = u 2) (saved : Keeps CoreSha.saved w u) : Keeps lateKept w u := by
  rv_keeps

/-- The registers. The function works on the transaction `i`, whose object is at `a`. -/
structure RunRegs (r : Nat → Word) (a : Word) (i : Nat) (u : Nat → Word) : Prop where
  /-- The stack pointer. -/
  u2 : u 2 = r 2 - 3120#64
  /-- The transaction. -/
  u8 : u 8 = a
  /-- The view. -/
  u9 : u 9 = r 14
  /-- The index. -/
  u21 : u 21 = BitVec.ofNat 64 i
  /-- The block. -/
  u24 : u 24 = r 11
  /-- The entry of the block in the index. -/
  u26 : u 26 = r 13
  /-- Registers that no function changes. -/
  kept : Keeps [3, 4] u r

/-- The registers after code that leaves them alone. -/
theorem RunRegs.after (h : RunRegs r a i u) (same : Keeps runKept w u) : RunRegs r a i w :=
  ⟨(same 2 (by decide)).trans h.u2, (same 8 (by decide)).trans h.u8, (same 9 (by decide)).trans
    h.u9, (same 21 (by decide)).trans h.u21, (same 24 (by decide)).trans h.u24,
    (same 26 (by decide)).trans h.u26, fun k mem => (same k (by revert k; decide)).trans
      (h.kept k mem)⟩

end BtcLean.Impl.ISA.RV64.Chain
