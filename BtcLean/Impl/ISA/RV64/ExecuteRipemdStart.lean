import BtcLean.Impl.ISA.RV64.ExecuteRipemdCall

/-!
  # The RV64 Ripemd160 helper's stack allocation

  The direct path past the guard takes a 168-byte frame.
  Offsets in this proof use the stack pointer after that allocation.

  Checked claims:
  * The return address and the argument pointer occupy distinct slots.
  * Execution reaches the first byte clear with the SHA-256 slice intact.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {sp : Word}

/-- Ripemd160 stores the caller link and the incoming slice pointer. -/
def ripemdSpills (m : Memory) (sp link ptr : Word) : Memory :=
  storeLE 8 (storeLE 8 m (sp + 0) link) (sp + 200) ptr

/-- The two spills preserve every read outside the handler's stack frame. -/
theorem ripemdSpills_framed (m : Memory) (sp link ptr : Word) :
    Framed m (ripemdSpills m sp link ptr) sp 208 :=
  Framed.write (by decide) (Framed.write (by decide) (fun _ _ _ => rfl))

/-- The actual stack check and frame setup preserve the incoming digest
and address the caller's 20-byte return area. -/
theorem ripemdEnter (mapped : Mapped btcdRV64Ripemd160Base btcdRV64Ripemd160 m)
    (ex : TextAccess p btcdRV64Ripemd160Base btcdRV64Ripemd160.size)
    (safe : DisjointRead sp 208 btcdRV64Ripemd160Base btcdRV64Ripemd160.size)
    (write : Span p.writable sp 208) (aligned : sp.toNat % 8 = 0)
    (stack : r 2 = sp + 168) (guard : DataAccess p.readable (r 27 + 16) 8)
    (room : (readLE m (r 27 + 16) 8).toNat < (sp + 128).toNat) :
    CheckedArrives p ⟨btcdRV64Ripemd160Base, r, m⟩ (fun t =>
      t.pc = btcdRV64Ripemd160Base + 48 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
      t.regs 5 = sp + 176 ∧ t.regs 10 = r 10 ∧ t.regs 11 = r 11 ∧ t.regs 12 = r 12 ∧
      t.mem = ripemdSpills m sp (r 1) (r 10)) := by
  rv_block mapped
  simp only [stack, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨guard, ?_⟩
  rw [ite_eq_left (by exact decide_eq_true room)]
  rv_block mapped
  simp only [stack, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  have saved := mapped.afterStore 8 (r 1) (safe.storeField 0 8 (by decide))
  rv_block saved
  simp only [stack, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  rw [store64_twice]
  rv_block saved
  simp only [BitVec.reduceAdd, store64]
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  have slice := saved.afterStore 8 (r 10) (safe.storeField 200 8 (by decide))
  rv_block slice 48
  exact ⟨_, .refl, rfl, BitVec.add_zero sp, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.Execute
