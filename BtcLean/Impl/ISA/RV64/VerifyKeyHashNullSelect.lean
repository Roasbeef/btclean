import BtcLean.Impl.ISA.RV64.VerifyKeyHashNullConsume

/-!
  # Selecting the RV64 false result after a null signature

  A zero signature pointer branches past both sized delete and the
  subsequent end-pointer reload. The destination remains in s9.

  Checked claims:
  * The null branch supplies the first array slot in s9.
  * A false decision selects the empty Boolean vector in that slot.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifyWitness (sp away)
open Core.SequencePool (headers payload)
open Verify (child)

set_option maxRecDepth 65536

variable {hash key : List UInt8} {array : Word} {m : Memory} {r : Nat → Word}
  {v x : State} {ctx : LoopFrame}

open VerifySequenceFixture (access)

/-- Starting after the skipped reload, the interpreter uses the retained
start pointer for a false result and takes the spare-capacity branch. -/
theorem selectNullResult
    (mapped : Text.Mapped coreRV64EvalScriptBase coreRV64EvalScript m)
    (ex : TextAccess permissions coreRV64EvalScriptBase coreRV64EvalScript.size)
    (top : r 2 = child sp) (head : r 9 = sp + 56) (slot : r 25 = array)
    (value : readLE m (child sp + 202) 1 = 0)
    (limit : readLE m (sp + 56 + 16) 8 = array + 96) :
    CheckedArrives permissions ⟨coreRV64EvalScriptBase + 7442, r, m⟩ (fun t =>
      t.pc = coreRV64EvalScriptBase + 7474 ∧ t.regs 25 = array ∧
      t.regs 26 = booleanVector false ∧ t.regs 8 = booleanLength false ∧
      DepthRegs r t.regs ∧ t.mem = m) := by
  rv_window mapped ex
  rw [top]
  refine ⟨access (by decide), ?_⟩
  rw [value, ite_eq_right (by decide)]
  rv_window mapped ex
  rw [head]
  refine ⟨access (by decide), ?_⟩
  rw [limit, slot, ite_eq_left (by simp)]
  refine ⟨_, .refl, rfl, slot, rfl, rfl, ⟨?_, rfl⟩, rfl⟩
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> rfl

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The checked key release and signature pop leave the decision byte
and spare capacity intact. The next branch selects the null vector. -/
theorem NullOperandsReleased.select
    (released : NullOperandsReleased key v x)
    (entry : VectorFramedResult hash [] key 0 (payload 1) (headers 4) false v ctx)
    (size : hash.length = 20) :
    CheckedArrives permissions x (fun t =>
      t.pc = coreRV64EvalScriptBase + 7474 ∧ t.regs 25 = headers 4 ∧
      t.regs 26 = booleanVector false ∧ t.regs 8 = booleanLength false ∧
      DepthRegs x.regs t.regs ∧ t.mem = x.mem) := by
  obtain ⟨image, ex⟩ := (released.image entry.active.image).interpreter size
  obtain ⟨_, dst, _, regs⟩ := entry.active.regs
  have limit : readLE x.mem (sp + 56 + 16) 8 = headers 4 + 96 := by
    rw [released.mem, emptyItems, store64, DisjointRead.read_store (away (by decide))]
    exact entry.active.store.header.2.2
  have value : readLE x.mem (child sp + 202) 1 = 0 := by
    rw [released.mem, emptyItems, store64, DisjointRead.read_store (away (by decide))]
    exact entry.byte
  have next := selectNullResult image ex ((released.regs.1 2 (by decide)).trans regs.1.1)
    ((released.regs.1 9 (by decide)).trans (regs.1.2.2.2.1.trans dst)) released.slot value limit
  rw [← released.pc] at next
  exact next

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
