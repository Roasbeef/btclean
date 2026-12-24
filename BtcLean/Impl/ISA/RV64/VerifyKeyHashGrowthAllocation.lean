import BtcLean.Impl.ISA.RV64.VerifyKeyHashGrowthMalloc
import BtcLean.Impl.ISA.RV64.VerifyKeyHashGrowthSpace

/-!
  # The RV64 script allocation response

  The linked allocator is external. The pool supplies the first
  signature buffer only at the specific bounded request site. The
  freshness proof remains a separate requirement on the caller.

  Checked claims:
  * The request reaches the real resolved entry and returns at its link.
  * The memory, capacity and old inline size survive allocation.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access imageIndex executable)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {n width : Nat}
  {ptr address array : Word} {script hash signature key : List UInt8}
  {s t u v w x y z b : State}

open Core.SequencePool (signatureBuffer)
open VerifySequencePool (respond)
open VerifyWitness (allocate)

variable {cap : Nat} {keep : Word → Prop}

/-- An allocation goes through the mapped stub and the resolved
service at the actual request size. The buffer is fresh relative
to the supplied live set. -/
def MallocPath (keep : Word → Prop) (cap : Nat) (s t : State) : Prop :=
  ∃ call, CheckedTrace permissions s call ∧ call.pc = 0x5500 ∧
    call.regs 1 = coreRV64PrevectorChangeBase + 112 ∧ call.regs 2 = insertFrame ∧
    insertFrame.toNat % 16 = 0 ∧ call.regs 10 = word cap ∧
    respond call = some t ∧ GetOp.Resumes keep call t ∧
    t.regs 10 = signatureBuffer ∧ t.mem = call.mem ∧
    Core.Heap.Fresh keep permissions.readable permissions.writable 0 0 signatureBuffer cap

/-- The scoped malloc response supplies the reserved region at every
capacity the linked growth branch can request. -/
theorem mallocReply (pc : s.pc = 0x5500)
    (link : s.regs 1 = coreRV64PrevectorChangeBase + 112) (arg : s.regs 10 = word cap)
    (lo : 43 ≤ cap) (hi : cap ≤ 784) :
    respond s = some (allocate s signatureBuffer) := by
  have count : (s.regs 10).toNat = cap := by
    rw [arg, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [respond, pc, count, link, ite_eq_right (by decide),
    ite_eq_right (fun h => (by decide : (0x5500 : Word) ≠ VerifyWitness.fill) h.1),
    ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left ⟨rfl, rfl, lo, hi⟩]

/-- A stub and its response need only preserve the growth routine's
saved registers and frame. -/
theorem GrowthLive.after (h : GrowthLive r q) {a : Nat → Word}
    (same : ∀ j, j ∈ [2, 3, 4, 8, 19, 21, 22, 23, 24, 25, 26, 27] → a j = q j) :
    GrowthLive r a := by
  refine ⟨(same 2 (by decide)).trans h.1, (same 8 (by decide)).trans h.2.1,
    (same 19 (by decide)).trans h.2.2.1, ?_⟩
  intro j hj
  apply Eq.trans _ (h.2.2.2 j hj)
  exact same j (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hj ⊢; tauto)

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The real PLT load preserves the measured width and capacity,
and the resolved call returns non-null storage without a memory write. -/
theorem AtMalloc.invoke (h : AtMalloc r m width cap s) (image : ScriptImage script s.mem)
    (size : script.length ≤ 10000) (lo : 43 ≤ cap) (hi : cap ≤ 784)
    (fresh : Core.Heap.Fresh keep permissions.readable permissions.writable 0 0
      signatureBuffer cap) :
    ∃ t, MallocPath keep cap s t ∧ t.pc = coreRV64PrevectorChangeBase + 112 ∧
      t.regs 10 = signatureBuffer ∧ t.regs 9 = word cap ∧ t.regs 18 = word width ∧
      GrowthLive r t.regs ∧ t.mem = m := by
  obtain ⟨pc, link, arg, capacity, count, held, same⟩ := h
  obtain ⟨call, path, entry, mem, regs⟩ := image.malloc size s.regs
  rw [← pc] at path
  have ra := (regs 1 (by decide) (by decide)).trans link
  have top := (regs 2 (by decide) (by decide)).trans held.1
  have request := (regs 10 (by decide) (by decide)).trans arg
  refine ⟨allocate call signatureBuffer, ⟨call, path, entry, ra, top, by decide, request,
    mallocReply entry ra request lo hi, VerifyPairExample.allocated _ _ _, rfl, rfl, fresh⟩,
    ra, rfl, (regs 9 (by decide) (by decide)).trans capacity,
    (regs 18 (by decide) (by decide)).trans count, held.after ?_, mem.trans same⟩
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  simpa [allocate, put, show j ≠ 10 by omega] using regs j (by omega) (by omega)

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
