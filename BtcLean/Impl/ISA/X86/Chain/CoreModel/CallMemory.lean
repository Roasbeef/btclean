import BtcLean.Impl.ISA.RV64.Chain.CoreModel.BlockMemory
import BtcLean.Impl.ISA.X86.Chain.CoreModel.ModelLibrary

/-!
  # The stack of a call in the memory of the model on x86-64

  The caller has pushed the return address, so the stack pointer is eight bytes behind an address
  that is a multiple of 16. The return address is zero, because no range of the memory is there.

  Checked claims:
  * `call_link`: the return address is canonical.
  * `call_top`: it can be read.
  * `call_stack`, `call_taken`: the function owns the stack below it.
  * `call_apart`: the stack is not in a lower object.
-/

namespace BtcLean.Impl.ISA.X86.Chain.CoreModel

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Chain.CoreModel (arena_owned coreHeap far_apart high owned_high stackAt)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The stack pointer at the start. The return address is there. -/
abbrev entryAt : Word := stackAt + 8#64

variable {extra : List (Word × Array (BitVec 8))} {blank m : Memory} {a : Word} {d k n : Nat}

/-- The return address is canonical. -/
theorem call_link (below : ∀ t ∈ extra, t.1.toNat + t.2.size ≤ stackAt.toNat) :
    Canonical (readLE (first extra) entryAt 8) := by
  rw [first_blank (by decide) (by decide) fun t mem => (below t mem).trans (by decide)]
  change (0#64).toNat < 2 ^ 47
  decide

/-- The return address can be read. -/
theorem call_top : Shown (reads rights) 8 (entryAt, 8) := by
  have own := owned_high (a := entryAt) (n := 8) (al := 8) (by decide) (by decide) (by decide)
  exact own.1

private theorem depth_at (few : d ≤ 2 ^ 20) :
    (entryAt - BitVec.ofNat 64 d).toNat = 2 ^ 33 + 8 - d := by
  have at_ : (entryAt : Word).toNat = 2 ^ 33 + 8 := by decide
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, at_]
  omega

/-- The function owns the stack below the return address. -/
theorem call_stack (even : d % 16 = 8) (few : d ≤ 2 ^ 20) :
    Owned (reads rights) (writes rights) 16 (entryAt - BitVec.ofNat 64 d, d) := by
  have at_ := depth_at few
  have bound : high = 2 ^ 31 := rfl
  exact owned_high (by omega) (by omega) (by omega)

/-- The allocator does not have the stack. -/
theorem call_taken (few : d ≤ 2 ^ 20) :
    (coreHeap blank).Owned m (entryAt - BitVec.ofNat 64 d) (d + 8) :=
  arena_owned (by rw [depth_at few]; omega)

/-- The stack is not in an object that ends below it. -/
theorem call_apart (few : d ≤ 2 ^ 20) (small : n = d + 8) (low : a.toNat + k ≤ 2 ^ 32 + 2 ^ 20) :
    Apart (entryAt - BitVec.ofNat 64 d, n) (a, k) := by
  have at_ := depth_at few
  exact far_apart (by omega) (by omega) (by omega)

end BtcLean.Impl.ISA.X86.Chain.CoreModel
