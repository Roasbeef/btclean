import BtcLean.Impl.ISA.RV64.EvalPayloadSpareEntry

/-!
  # Copying a payload into an unused RV64 stack slot

  The reader vector already has its own allocation. The element
  needs independent storage even if the next read reuses that buffer.
  The interpreter copies a single byte without a library call.

  Checked claims:
  * The inserted header uses the returned pointer and exact length.
  * Longer copies reach the memmove PLT with the real SysV arguments.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Payload.Spare

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word Keeps)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop} {response : State → Option State}
  {bias base fn sp stack array slot buf ptr stop a : Word} {m heap out : Memory}
  {s t u v : State} {r regs : Nat → Word} {d count n k cap : Nat} {bytes : List UInt8}

open StackCopy (prepared)

/-- After preparing the unused slot the interpreter either copies
one byte or calls memmove with the exact source and destination. -/
def Transfer (base slot buf ptr : Word) (n : Nat) (r : Nat → Word) (m : Memory) (t : State) :
    Prop :=
  Held r t.regs ∧ t.regs 8 = slot ∧ t.regs 20 = word n ∧
    if n = 1 then
      t.pc = base + 1258 ∧ t.regs 15 = ptr ∧
        Copy.Prefix (prepared m slot ptr n) t.mem buf ptr n n
    else
      t.pc = base + -6191744 ∧ t.regs 1 = base + 1256 ∧ t.regs 10 = ptr ∧
      t.regs 11 = buf ∧ t.regs 12 = word n ∧ t.mem = prepared m slot ptr n

set_option maxHeartbeats 2400000 in
-- Decode the three slot writes and both copy paths, including the distant byte branch.
/-- On return from operator new, the interpreter prepares the
element, reloads the reader length and executes the copy branch. -/
theorem transfer (mapped : Text.Mapped base coreRV64EvalScript m)
    (access : Span p.readable (regs 2) 1744) (aligned : (regs 2).toNat % 8 = 0)
    (space : Span p.writable slot 24) (wa : slot.toNat % 8 = 0)
    (frame : DisjointRead slot 24 (regs 2) 1744)
    (input : readLE m (regs 2 + 320) 8 = buf + word n)
    (start : readLE m (regs 2 + 312) 8 = buf) (pos : 0 < n) (bound : n ≤ 520)
    (read : Span p.readable buf n) (write : Span p.writable ptr n)
    (apart : DisjointRead ptr n buf n) (held : Held r regs)
    (cursor : regs 8 = slot) (length : regs 20 = word n) (dest : regs 10 = ptr)
    (ex : TextAccess p base coreRV64EvalScript.size) :
    CheckedArrives p ⟨base + 1214, regs, m⟩ (Transfer base slot buf ptr n r m) := by
  rv_window mapped ex
  rw [cursor, dest]
  refine writeWord ex ⟨wa, by simpa using space.field 0 8 (by decide)⟩ mapped ?_
  intro first
  rv_window first ex
  rw [cursor, length, BitVec.add_comm (word n)]
  refine writeWord ex (Spend.rvSlot space wa (by decide) (by decide) (by decide)) first ?_
  intro second
  rv_window second ex
  rw [cursor]
  refine ⟨Spend.rvSlot access aligned (by decide) (by decide) (by decide), ?_⟩
  have source : readLE (store64 (store64 m slot ptr) (slot + 8) ptr)
      (regs 2 + 312) 8 = buf := by
    have gap := frame.field 312 8 (by decide)
    exact ((gap.storeField 8 8 (by decide)).read_store (store64 m slot ptr) ptr).trans
      (((Output.narrow gap (by decide : 8 ≤ 24)).read_store m ptr).trans start)
  rw [source]
  refine writeWord ex (Spend.rvSlot space wa (by decide) (by decide) (by decide)) second ?_
  intro written
  rv_window written ex
  refine ⟨Spend.rvSlot access aligned (by decide) (by decide) (by decide), ?_⟩
  have stop : readLE (prepared m slot ptr n) (regs 2 + 320) 8 = buf + word n :=
    (StackCopy.prepared_frame m slot ptr n _ _ (frame.field 320 8 (by decide))).trans input
  have diff : buf + word n - buf = word n := by rw [BitVec.add_comm, BitVec.add_sub_cancel]
  have many : ((1 : Word).toInt < (word n).toInt) ↔ 1 < n := by
    simp only [word, BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, BitVec.reduceToNat]
    split_ifs <;> omega
  erw [stop, diff]
  by_cases one : n = 1
  · rw [ite_eq_right (by simpa only [decide_eq_true_eq, many] using
      (show ¬1 < n by omega))]
    subst n
    rv_window written ex
    rv_window written ex
    rv_window written ex
    refine ⟨⟨Nat.mod_one _, read⟩, ⟨Nat.mod_one _, write⟩, ?_⟩
    have updated : Text.Mapped base coreRV64EvalScript
        (storeLE 1 (prepared m slot ptr 1) ptr
          (readLE (prepared m slot ptr 1) buf 1)) := by
      intro i hi
      exact (write.store_outside (p.protectedCode _ (ex.2.2 i hi)) _ _).trans (written i hi)
    rv_window updated ex
    refine ⟨_, .refl, ?_, cursor, rfl, ?_⟩
    · intro j hj
      refine Eq.trans ?_ (held j hj)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      simp (disch := omega) only [put_apply, ite_eq_right, ite_true]
    rw [ite_eq_left rfl]
    refine ⟨rfl, rfl, ?_⟩
    simpa only [word, BitVec.add_zero] using
      (Copy.start (m := prepared m slot ptr 1)).advance apart (by decide) (by decide)
  rw [ite_eq_left (by simpa only [decide_eq_true_eq, many] using (show 1 < n by omega))]
  rv_window written ex
  rw [Guard.aligned_add ex.1 (by decide)]
  refine ⟨_, .refl, ?_, cursor, rfl, ?_⟩
  · intro j hj
    refine Eq.trans ?_ (held j hj)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    simp (disch := omega) only [put_apply, ite_eq_right]
  rw [ite_eq_right one]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.Eval.Payload.Spare
