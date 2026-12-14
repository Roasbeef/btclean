import BtcLean.Impl.ISA.RV64.EvalPayloadSpareEntry

/-!
  # The first allocation in RV64 Core's OP_DUP handler

  EvalScript reads the last occupied slot before growing the stack.
  It first copies the payload into a temporary vector in its own
  frame. The stack can move during the subsequent insertion.

  Checked claims:
  * A live nonempty top selects the allocation path.
  * The request uses the exact payload length, retains the source
    slot and clears only the temporary header.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Dup

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Payload.Spare (writeWord)

set_option maxRecDepth 65536

variable {p : Permissions} {base sp array slot buf ptr : Word}
  {r regs : Nat → Word} {m : Memory} {n : Nat}

/-- OP_DUP retains the caller registers and the active condition
sentinel in x24 across both copies and the release. -/
def LoopRegs (r regs : Nat → Word) : Prop :=
  ∀ j, j ∈ [2, 3, 4, 9, 18, 19, 21, 22, 23, 24, 27] → regs j = r j

set_option maxHeartbeats 2100000 in
-- Decode the stack loads and three stores before resolving the call.
/-- For an occupied top slot holding one to 520 bytes, OP_DUP
requests exactly that many bytes and preserves the loop registers. -/
theorem request (mapped : Text.Mapped base coreRV64EvalScript m)
    (ex : TextAccess p base coreRV64EvalScript.size)
    (write : Span p.writable (r 2) 1744) (aligned : (r 2).toNat % 8 = 0)
    (stack : Span p.readable (r 9) 24) (sa : (r 9).toNat % 8 = 0)
    (bottom : readLE m (r 9) 8 = array) (finish : readLE m (r 9 + 8) 8 = slot + 24)
    (live : slot + 24 ≠ array) (read : Span p.readable slot 24) (wa : slot.toNat % 8 = 0)
    (start : readLE m slot 8 = buf) (input : readLE m (slot + 8) 8 = buf + word n)
    (pos : 0 < n) (bound : n ≤ 520) :
    CheckedArrives p ⟨base + 4600, r, m⟩ (fun t =>
      t.pc = base + 0x20f6be ∧ t.regs 1 = base + 4672 ∧ t.regs 10 = word n ∧
      LoopRegs r t.regs ∧ t.regs 8 = slot ∧ t.regs 20 = word n ∧
      t.mem = StackCopy.clearHeader m (r 2 + 648)) := by
  rv_window mapped ex
  refine ⟨Spend.rvSlot stack sa (by decide) (by decide) (by decide),
    ⟨sa, by simpa using stack.field 0 8 (by decide)⟩, ?_⟩
  rw [bottom, finish, ite_eq_left (by simpa using live)]
  rv_window mapped ex
  have positive : slot + 24 - array ≠ 0 := by
    intro eq
    apply live
    rw [← BitVec.sub_add_cancel (slot + 24) array, eq]
    exact BitVec.zero_add array
  rw [ite_eq_left (by simpa using positive)]
  rv_window mapped ex
  have top : array + (slot + 24 - array + -24) = slot := by
    rw [← BitVec.add_assoc, BitVec.add_comm array, BitVec.sub_add_cancel, BitVec.add_assoc]
    exact BitVec.add_zero _
  have next : array + (slot + 24 - array + (-24 + 8)) = slot + 8 := by
    rw [← BitVec.add_assoc (slot + 24 - array), ← BitVec.add_assoc, top]
  rw [top, next]
  refine ⟨⟨wa, by simpa using read.field 0 8 (by decide)⟩,
    Spend.rvSlot read wa (by decide) (by decide) (by decide), ?_⟩
  rw [input, start]
  refine writeWord ex (Spend.rvSlot write aligned (by decide) (by decide) (by decide)) mapped ?_
  intro first
  rv_window first ex
  refine writeWord ex (Spend.rvSlot write aligned (by decide) (by decide) (by decide)) first ?_
  intro second
  rv_window second ex
  refine writeWord ex (Spend.rvSlot write aligned (by decide) (by decide) (by decide)) second ?_
  intro cleared
  rv_window cleared ex
  have diff : buf + word n - buf = word n := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel]
  have ne : buf + word n ≠ buf := by
    intro eq
    rw [eq, BitVec.sub_self] at diff
    have zero := congrArg BitVec.toNat diff
    simp only [word, BitVec.toNat_ofNat] at zero
    omega
  rw [ite_eq_left (by simpa using ne), diff]
  rv_window cleared ex
  have nonneg : ¬ (word n).toInt < BitVec.toInt (0 : Word) := by
    simp only [word, BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, BitVec.reduceToNat]
    omega
  rw [ite_eq_left (by simpa using nonneg)]
  rv_window cleared ex
  rw [Guard.aligned_add ex.1 (by decide)]
  refine ⟨_, .refl, rfl, rfl, rfl, ?_, rfl, rfl, ?_⟩
  · intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    simp (disch := omega) only [put_apply, ite_eq_right]
  rw [StackCopy.clearHeader, BitVec.add_assoc, BitVec.add_assoc]
  rfl

end BtcLean.Impl.ISA.RV64.Eval.Dup
