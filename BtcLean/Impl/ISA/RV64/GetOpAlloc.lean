import BtcLean.Impl.ISA.RV64.GetOpPayload
import BtcLean.Impl.ISA.Frame

/-!
  # Allocation calls in the RV64 GetScriptOp

  When the output vector is too small, the reader saves two words across
  each call. The claims end on entry to the pinned runtime symbols.

  Checked claims:
  * The reader requests the payload length from operator new.
  * For a non-null old buffer, sized delete receives its start and capacity.
  * Both calls set their own return addresses and preserve all other
    general registers except for argument setup.
-/

namespace BtcLean.Impl.ISA.RV64.GetOp

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word word_signed)

set_option maxRecDepth 8192

variable {base old : Word} {m : Memory} {n cap : Nat} {r : Nat → Word}

/-- A represented payload length passes the signed check. The linked call
reaches operator new with the length in a0 and a2 and a3 on the stack. -/
theorem alloc (hm : Mapped base coreRV64GetOp m)
    (aligned : base &&& ~~~1 = base)
    (safe : DisjointRead (r 2) 16 base coreRV64GetOp.size)
    (len : r 21 = word n) (fit : n < 2 ^ 31) :
    Arrives ⟨base + 300, r, m⟩ fun t =>
      t.pc = base - coreRV64GetOpBase + coreRV64OperatorNewBase ∧
      t.regs 1 = base + 318 ∧ t.regs 10 = word n ∧
      t.mem = store64 (store64 m (r 2 + 8) (r 13)) (r 2) (r 12) ∧
      ∀ j, j ≠ 1 → j ≠ 10 → t.regs j = r j := by
  rv_block hm
  rw [len, word_signed (by omega), ite_eq_right (by simp)]
  rv_block hm
  have one := mapped_store (off := 8) (n := 8) (v := r 13) safe (by decide) hm
  rv_block one
  have two := one.afterStore (a := r 2) 8 (r 12)
    (fun i hi => le_trans (by decide : 8 ≤ 16) (safe i hi))
  rv_block two
  refine ⟨_, .refl, ?_, rfl, len, rfl, ?_⟩
  · dsimp only [coreRV64GetOpBase, coreRV64OperatorNewBase]
    bv_decide
  · intro j link arg
    simp [put_apply, link, arg]

/-- The linked delete call passes the old allocation and its capacity in
a0 and a1 and saves the two output references in the opposite order. -/
theorem release (hm : Mapped base coreRV64GetOp m)
    (aligned : base &&& ~~~1 = base)
    (safe : DisjointRead (r 2) 16 base coreRV64GetOp.size)
    (ptr : readLE m (r 13) 8 = old) (nonnull : old ≠ 0)
    (limit : readLE m (r 13 + 16) 8 = old + word cap) :
    Arrives ⟨base + 350, r, m⟩ fun t =>
      t.pc = base - coreRV64GetOpBase + coreRV64SizedDeleteBase ∧
      t.regs 1 = base + 370 ∧ t.regs 10 = old ∧ t.regs 11 = word cap ∧
      t.mem = store64 (store64 m (r 2 + 8) (r 12)) (r 2) (r 13) ∧
      ∀ j, j ≠ 1 → j ≠ 10 → j ≠ 11 → t.regs j = r j := by
  rv_block hm
  rw [ptr, ite_eq_right (by simpa using nonnull)]
  rv_block hm
  have one := mapped_store (off := 8) (n := 8) (v := r 12) safe (by decide) hm
  rv_block one
  have two := one.afterStore (a := r 2) 8 (r 13)
    (fun i hi => le_trans (by decide : 8 ≤ 16) (safe i hi))
  rv_block two
  refine ⟨_, .refl, ?_, rfl, rfl, ?_, rfl, ?_⟩
  · dsimp only [coreRV64GetOpBase, coreRV64SizedDeleteBase]
    bv_decide
  · dsimp only
    rw [limit, BitVec.add_comm old, BitVec.add_sub_cancel]
    rfl
  · intro j link ptrArg sizeArg
    simp [put_apply, link, ptrArg, sizeArg]

end BtcLean.Impl.ISA.RV64.GetOp
