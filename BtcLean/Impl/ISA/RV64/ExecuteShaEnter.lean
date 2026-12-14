import BtcLean.Impl.ISA.RV64.ExecuteHashInvoke

/-!
  # The RV64 Hash160 helper's stack allocation

  The direct path past the guard takes a 120-byte frame.
  Offsets in this proof use the same origin as the opcode handler.

  Checked claims:
  * The return address and the argument pointer occupy distinct slots.
  * Execution reaches the first byte clear with the key slice intact.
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

/-- Hash160 stores the caller link and the incoming slice pointer. -/
def shaSpills (m : Memory) (sp link ptr : Word) : Memory :=
  storeLE 8 (storeLE 8 m (sp + 16) link) (sp + 168) ptr

/-- The two spills preserve every read outside the handler's stack frame. -/
theorem shaSpills_framed (m : Memory) (sp link ptr : Word) :
    Framed m (shaSpills m sp link ptr) sp 296 :=
  Framed.write (by decide) (Framed.write (by decide) (fun _ _ _ => rfl))

/-- The actual stack check and frame setup preserve the incoming key
and address the caller's 20-byte return area. -/
theorem shaEnter (mapped : Mapped btcdRV64Hash160Base btcdRV64Hash160 m)
    (ex : TextAccess p btcdRV64Hash160Base btcdRV64Hash160.size)
    (safe : DisjointRead sp 296 btcdRV64Hash160Base btcdRV64Hash160.size)
    (write : Span p.writable sp 296) (aligned : sp.toNat % 8 = 0)
    (stack : r 2 = sp + 136) (guard : DataAccess p.readable (r 27 + 16) 8)
    (room : (readLE m (r 27 + 16) 8).toNat < (sp + 136).toNat) :
    CheckedArrives p ⟨btcdRV64Hash160Base, r, m⟩ (fun t =>
      t.pc = btcdRV64Hash160Base + 44 ∧ t.regs 2 = sp + 16 ∧ t.regs 27 = r 27 ∧
      t.regs 5 = sp + 144 ∧ t.regs 10 = r 10 ∧ t.regs 11 = r 11 ∧ t.regs 12 = r 12 ∧
      t.mem = shaSpills m sp (r 1) (r 10)) := by
  rv_block mapped
  rw [stack]
  refine ⟨guard, ?_⟩
  rw [ite_eq_left (by exact decide_eq_true room)]
  rv_block mapped
  simp only [stack, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  have saved := mapped.afterStore 8 (r 1) (safe.storeField 16 8 (by decide))
  rv_block saved
  simp only [stack, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  rw [store64_twice]
  rv_block saved
  simp only [BitVec.reduceAdd, store64]
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  have slice := saved.afterStore 8 (r 10) (safe.storeField 168 8 (by decide))
  rv_block slice 44
  exact ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.Execute
