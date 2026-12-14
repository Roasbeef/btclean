import BtcLean.Impl.ISA.RV64.EvalDupPrepare

/-!
  # Copying the inherited item on RV64

  OP_DUP reads the source slot again after allocation. It copies
  one byte inline and calls memmove for longer items.

  Checked claims:
  * For one byte, the destination already holds the source byte
    when Core rejoins the common header update.
  * For two to 520 bytes, the linked call passes the payload
    pointers and length to the memmove stub.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Dup

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Payload.Spare (writeWord)

set_option maxRecDepth 65536

variable {p : Permissions} {base sp array slot buf ptr : Word}
  {r regs : Nat → Word} {m : Memory} {n : Nat}

/-- The inline case carries the loaded stack end and limit. The
bulk case carries the three memmove arguments and its return link. -/
def Transfer (base buf ptr finish limit : Word) (n : Nat)
    (r : Nat → Word) (m : Memory) (t : State) : Prop :=
  LoopRegs r t.regs ∧ t.regs 20 = word n ∧
    if n = 1 then
      t.pc = base + 4726 ∧ t.regs 15 = ptr ∧ t.regs 26 = finish ∧ t.regs 13 = limit ∧
        Core.Copy.Prefix m t.mem buf ptr n n
    else
      t.pc = base + -6191744 ∧ t.regs 1 = base + 4718 ∧ t.regs 10 = ptr ∧
        t.regs 11 = buf ∧ t.regs 12 = word n ∧ t.mem = m

set_option maxHeartbeats 900000 in
-- Check the distant one-byte case and the separate bulk call from one branch.
/-- The fresh buffer receives the single source byte inline or
becomes the destination of an exact-length memmove request. -/
theorem transfer {finish limit : Word} (mapped : Text.Mapped base coreRV64EvalScript m)
    (ex : TextAccess p base coreRV64EvalScript.size)
    (stack : Span p.readable (r 9) 24) (sa : (r 9).toNat % 8 = 0)
    (endPtr : readLE m (r 9 + 8) 8 = finish) (capacity : readLE m (r 9 + 16) 8 = limit)
    (access : Span p.readable slot 24) (wa : slot.toNat % 8 = 0)
    (start : readLE m slot 8 = buf) (input : readLE m (slot + 8) 8 = buf + word n)
    (pos : 0 < n) (bound : n ≤ 520)
    (read : Span p.readable buf n) (write : Span p.writable ptr n)
    (apart : DisjointRead ptr n buf n) (held : LoopRegs r regs)
    (cursor : regs 8 = slot) (dest : regs 15 = ptr) :
    CheckedArrives p ⟨base + 4688, regs, m⟩ (Transfer base buf ptr finish limit n r m) := by
  rv_window mapped ex
  rw [cursor]
  refine ⟨⟨wa, by simpa using access.field 0 8 (by decide)⟩,
    Spend.rvSlot access wa (by decide) (by decide) (by decide), ?_⟩
  have diff : buf + word n - buf = word n := by rw [BitVec.add_comm, BitVec.add_sub_cancel]
  have many : ((1 : Word).toInt < (word n).toInt) ↔ 1 < n := by
    simp only [word, BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, BitVec.reduceToNat]
    split_ifs <;> omega
  rw [input, start, diff]
  by_cases one : n = 1
  · rw [ite_eq_right (by simpa only [decide_eq_true_eq, many] using
      (show ¬1 < n by omega))]
    subst n
    rv_window mapped ex
    rv_window mapped ex
    rw [held 9 (by decide)]
    refine ⟨Spend.rvSlot stack sa (by decide) (by decide) (by decide),
      Spend.rvSlot stack sa (by decide) (by decide) (by decide), ?_⟩
    rw [endPtr, capacity]
    rv_window mapped ex
    rw [dest]
    refine ⟨⟨Nat.mod_one _, read⟩, ⟨Nat.mod_one _, write⟩, ?_⟩
    have updated : Text.Mapped base coreRV64EvalScript
        (storeLE 1 m ptr (readLE m buf 1)) := by
      intro i hi
      exact (write.store_outside (p.protectedCode _ (ex.2.2 i hi)) _ _).trans (mapped i hi)
    rv_window updated ex
    refine ⟨_, .refl, ?_, rfl, ?_⟩
    · intro j hj
      refine Eq.trans ?_ (held j hj)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      simp (disch := omega) only [put_apply, ite_eq_right, ite_true]
    rw [ite_eq_left rfl]
    refine ⟨rfl, dest, rfl, rfl, ?_⟩
    simpa only [word, BitVec.add_zero] using
      (Core.Copy.start (m := m)).advance apart (by decide) (by decide)
  rw [ite_eq_left (by simpa only [decide_eq_true_eq, many] using (show 1 < n by omega))]
  rv_window mapped ex
  rw [Guard.aligned_add ex.1 (by decide)]
  refine ⟨_, .refl, ?_, rfl, ?_⟩
  · intro j hj
    refine Eq.trans ?_ (held j hj)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    simp (disch := omega) only [put_apply, ite_eq_right]
  rw [ite_eq_right one]
  exact ⟨rfl, rfl, dest, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.Eval.Dup
