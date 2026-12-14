import BtcLean.Impl.ISA.RV64.EvalDupRequest

/-!
  # Preparing the OP_DUP temporary on RV64

  The interpreter sets the temporary's end to its start until
  it has copied all bytes of the source.

  Checked claims:
  * The handler installs the allocation and retains the original
    slot pointer through the reload of both payload bounds.
  * These stores change only the three temporary fields.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Dup

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Payload.Spare (writeWord)

set_option maxRecDepth 65536

variable {p : Permissions} {base sp array slot buf ptr : Word}
  {r regs : Nat → Word} {m : Memory} {n : Nat}

open BtcLean.Impl.ISA.Scan (Framed)

/-- Core writes the end and capacity before the start pointer. -/
def prepare (m : Memory) (sp ptr : Word) (n : Nat) : Memory :=
  store64 (store64 (store64 m (sp + 656) ptr) (sp + 664) (ptr + word n)) (sp + 648) ptr

/-- The preparation stores modify only the temporary header. -/
theorem prepare_frame (m : Memory) (sp ptr : Word) (n : Nat) :
    Framed m (prepare m sp ptr n) (sp + 648) 24 := by
  unfold prepare
  rw [show sp + 656 = sp + 648 + 8 by rw [BitVec.add_assoc]; rfl,
    show sp + 664 = sp + 648 + 16 by rw [BitVec.add_assoc]; rfl]
  conv => arg 2; arg 2; rw [← BitVec.add_zero (sp + 648)]
  iterate 3 apply Framed.write (by decide)
  exact fun _ _ _ => rfl

/-- When the allocation returns, the temporary has room for n
bytes and still contains no elements. -/
theorem prepare_header (m : Memory) (sp ptr : Word) (n : Nat) :
    Output.Header (prepare m sp ptr n) (sp + 648) ptr ptr (ptr + word n) := by
  unfold prepare Output.Header
  simp (disch := decide) only [BitVec.add_assoc, BitVec.reduceAdd, store64,
    DisjointRead.read_field, Scan.read_eight, true_and]
  exact ⟨Scan.read_eight .., Scan.read_eight ..⟩

/-- After allocation, Core initializes all three pointers before
reloading the top slot to choose a copy method. -/
theorem install (mapped : Text.Mapped base coreRV64EvalScript m)
    (ex : TextAccess p base coreRV64EvalScript.size)
    (write : Span p.writable (r 2) 1744) (aligned : (r 2).toNat % 8 = 0)
    (held : LoopRegs r regs) (cursor : regs 8 = slot) (len : regs 20 = word n)
    (dest : regs 10 = ptr) :
    CheckedArrives p ⟨base + 4672, regs, m⟩ (fun t =>
      t.pc = base + 4688 ∧ LoopRegs r t.regs ∧ t.regs 8 = slot ∧ t.regs 15 = ptr ∧
      t.mem = prepare m (r 2) ptr n) := by
  rv_window mapped ex
  rw [dest, held 2 (by decide)]
  refine writeWord ex (Spend.rvSlot write aligned (by decide) (by decide) (by decide)) mapped ?_
  intro first
  rv_window first ex
  rw [held 2 (by decide), len, BitVec.add_comm (word n)]
  refine writeWord ex (Spend.rvSlot write aligned (by decide) (by decide) (by decide)) first ?_
  intro second
  rv_window second ex
  rw [held 2 (by decide)]
  refine writeWord ex (Spend.rvSlot write aligned (by decide) (by decide) (by decide)) second ?_
  intro written
  refine ⟨_, .refl, rfl, ?_, cursor, rfl, rfl⟩
  intro j hj
  refine Eq.trans ?_ (held j hj)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  simp (disch := omega) only [put_apply, ite_eq_right]

end BtcLean.Impl.ISA.RV64.Eval.Dup
