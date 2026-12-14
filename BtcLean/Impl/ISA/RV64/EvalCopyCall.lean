import BtcLean.Impl.ISA.RV64.EvalProgram
import BtcLean.Impl.ISA.RV64.EvalReadReturn
import BtcLean.Impl.ISA.RV64.StackCopy

/-!
  # The RV64 interpreter's copy insertion call

  On a push opcode the data vector comes from the token reader. With
  minimal-push policy off and no capacity in the main stack, the
  interpreter passes the saved vector address to the insertion helper.

  Checked claims:
  * The helper receives the end cursor and the reader's vector.
  * The linked continuation checks the combined stack size and reaches
    the cursor test with the conditional sentinel restored.
-/

namespace BtcLean.Impl.ISA.RV64.Eval

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.Core

set_option maxRecDepth 65536

variable {p : Permissions} {r : Nat → Word} {m : Memory} {base a : Word} {n : Nat}

/-- At every relocation bias the target is the linked copy insertion
helper. Its guard and reciprocal match the interpreter's. -/
theorem copyTarget (bias : Word) :
    let base := bias + coreRV64EvalScriptBase
    base + -0x4b752 = bias + coreRV64StackCopyBase ∧
    base + -0x4b752 + 0x70719a#64 = base + 0x6bba48#64 ∧
    base + -0x4b752 + 0x2f6bca#64 = base + 0x2ab478#64 := by
  simp only [BitVec.add_assoc]
  exact ⟨rfl, rfl, rfl⟩

/-- With the policy check off and a full stack, the helper gets the
stack pointer, current end and saved source vector address. -/
theorem callCopyFull {start finish : Word} (mapped : Text.Mapped base body m)
    (access : Span p.readable (r 2) 1744) (aligned : (r 2).toNat % 8 = 0)
    (stack : Span p.readable (r 9) 24) (sa : (r 9).toNat % 8 = 0)
    (full : Output.Header m (r 9) start finish finish)
    (refs : References m (r 2))
    (off : readLE m (r 2 + 112) 8 = 0) (ex : TextAccess p base body.size) :
    CheckedArrives p ⟨base + 1146, r, m⟩ (fun t =>
      t.pc = base + -0x4b752 ∧ t.regs 1 = base + 1376 ∧ t.regs 10 = r 9 ∧
      t.regs 11 = finish ∧ t.regs 12 = r 2 + 312 ∧ t.mem = m ∧
      ∀ j, j ∉ [1, 8, 10, 11, 12, 15] → t.regs j = r j) := by
  rv_block mapped
  refine ⟨Spend.rvSlot access aligned (by decide) (by decide) (by decide), ?_⟩
  rw [off, ite_eq_left (by decide)]
  rv_block mapped
  refine ⟨Spend.rvSlot stack sa (by decide) (by decide) (by decide),
    Spend.rvSlot stack sa (by decide) (by decide) (by decide), ?_⟩
  rw [full.2.1, full.2.2, ite_eq_left (beq_self_eq_true finish)]
  rv_block mapped
  refine ⟨Spend.rvSlot access aligned (by decide) (by decide) (by decide), ?_⟩
  rw [refs.1]
  refine ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
  obtain ⟨j1, j8, j10, j11, j12, j15⟩ := hj
  simp [put_apply, j1, j8, j10, j11, j12, j15]

/-- With the policy check off and a null stack, the helper gets the
stack pointer, null insertion position and saved source vector address. -/
theorem callCopy (mapped : Text.Mapped base body m)
    (access : Span p.readable (r 2) 1744) (aligned : (r 2).toNat % 8 = 0)
    (stack : Span p.readable (r 9) 24) (sa : (r 9).toNat % 8 = 0)
    (empty : Output.Header m (r 9) 0 0 0) (refs : References m (r 2))
    (off : readLE m (r 2 + 112) 8 = 0) (ex : TextAccess p base body.size) :
    CheckedArrives p ⟨base + 1146, r, m⟩ (fun t =>
      t.pc = base + -0x4b752 ∧ t.regs 1 = base + 1376 ∧ t.regs 10 = r 9 ∧
      t.regs 11 = 0 ∧ t.regs 12 = r 2 + 312 ∧ t.mem = m ∧
      ∀ j, j ∉ [1, 8, 10, 11, 12, 15] → t.regs j = r j) :=
  callCopyFull mapped access aligned stack sa empty refs off ex

/-- After the copy, a main stack of at most 1000 items and an empty
alternate stack pass the size check. The active marker is restored. -/
theorem copyLimit (mapped : Text.Mapped base body m)
    (access : Span p.readable (r 2) 1744) (aligned : (r 2).toNat % 8 = 0)
    (stack : Span p.readable (r 9) 24) (sa : (r 9).toNat % 8 = 0)
    (inv : Text.Mapped (base + 0x2ab478#64) coreRV64InverseThree m)
    (read : DataAccess p.readable (base + 0x2ab478#64) 8)
    (start : readLE m (r 9) 8 = a) (finish : readLE m (r 9 + 8) 8 = a + BitVec.ofNat 64 (24 * n))
    (alt : readLE m (r 2 + 336) 8 = 0) (last : readLE m (r 2 + 344) 8 = 0)
    (size : n ≤ 1000) (ex : TextAccess p base body.size) :
    CheckedArrives p ⟨base + 1376, r, m⟩ (fun t =>
      t.pc = base + 508 ∧ t.mem = m ∧ t.regs 24 = -1 ∧
      ∀ j, j ∉ [12, 14, 15, 20, 24, 25, 26] → t.regs j = r j) := by
  rv_block mapped
  simp only [BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.rvSlot stack sa (by decide) (by decide) (by decide),
    ⟨sa, by simpa using stack.field 0 8 (by decide)⟩, read,
    Spend.rvSlot access aligned (by decide) (by decide) (by decide),
    Spend.rvSlot access aligned (by decide) (by decide) (by decide), ?_⟩
  rw [start, finish, alt, last, StackMove.inverse inv, count a (by omega)]
  rv_block mapped
  rw [ite_eq_left (by simp [BitVec.toNat_ofNat]; omega)]
  refine ⟨_, .refl, rfl, rfl, rfl, ?_⟩
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
  obtain ⟨j12, j14, j15, j20, j24, j25, j26⟩ := hj
  simp [put_apply, j12, j14, j15, j20, j24, j25, j26]

/-- When a final copy passes the stack limit and conditionals balance,
the next linked test is the common success branch. -/
theorem copyDone {sp : Word} {regs : Nat → Word}
    (image : Text.Mapped base coreRV64EvalScript m)
    (ex : TextAccess p base coreRV64EvalScript.size)
    (access : Span p.readable sp 1744) (aligned : sp.toNat % 8 = 0)
    (alt : readLE m (sp + 336) 8 = 0) (last : readLE m (sp + 344) 8 = 0)
    (top : regs 2 = sp) (gp : regs 3 = r 3) (tp : regs 4 = r 4) (error : regs 19 = r 16)
    (stack : Span p.readable (regs 9) 24) (sa : (regs 9).toNat % 8 = 0)
    (inv : Text.Mapped (base + 0x2ab478#64) coreRV64InverseThree m)
    (read : DataAccess p.readable (base + 0x2ab478#64) 8)
    (start : readLE m (regs 9) 8 = a)
    (finish : readLE m (regs 9 + 8) 8 = a + BitVec.ofNat 64 (24 * n))
    (size : n ≤ 1000) (final : readLE m (sp + 208) 8 = regs 27)
    (balanced : readLE m (sp + 96) 8 = 0) :
    ∃ next, CheckedTrace p ⟨base + 1376, regs, m⟩ ⟨base + 11122, next, m⟩ ∧
      next 2 = sp ∧ next 3 = r 3 ∧ next 4 = r 4 ∧ next 19 = r 16 := by
  have fits : 0 + 1408 ≤ coreRV64EvalScript.size := by decide +kernel
  have mapped := region_mapped image 0 1408
  have fetch := region_span ex.2 fits
  rw [BitVec.add_zero] at mapped fetch
  obtain ⟨⟨pc, rs, mem⟩, run, addr, same, _, kept⟩ :=
    copyLimit mapped (top.symm ▸ access) (top.symm ▸ aligned) stack sa inv read
      start finish (top.symm ▸ alt) (top.symm ▸ last) size ⟨ex.1, fetch⟩
  dsimp only at addr same kept
  subst pc mem
  obtain ⟨code, exec⟩ :=
    executableWindow image ex limitCode_eq (by decide) (by decide) (by decide +kernel)
  have cur := (kept 2 (by decide)).trans top
  obtain ⟨⟨dest, next, heap⟩, trace, target, eq, _, done⟩ :=
    advance (r := rs) code (cur.symm ▸ access) (cur.symm ▸ aligned) exec
  dsimp only at target eq done
  rw [cur, final, kept 27 (by decide), ite_eq_right (by omega), balanced,
    ite_eq_left rfl, BitVec.add_assoc] at target
  subst dest heap
  rw [BitVec.add_assoc] at trace
  refine ⟨next, run.trans trace, ?_, ?_, ?_, ?_⟩
  · exact (done _ (by decide) (by decide)).trans cur
  · exact (done _ (by decide) (by decide)).trans ((kept _ (by decide)).trans gp)
  · exact (done _ (by decide) (by decide)).trans ((kept _ (by decide)).trans tp)
  · exact (done _ (by decide) (by decide)).trans ((kept _ (by decide)).trans error)

/-- On the final iteration with balanced conditionals, a copy that
leaves the combined size within the limit returns true to the caller. -/
theorem returns_copy {saved : Memory} {sp guard canary : Word} {regs : Nat → Word}
    (frame : ExitFrame p saved m base sp guard canary r)
    (top : regs 2 = sp) (gp : regs 3 = r 3) (tp : regs 4 = r 4) (error : regs 19 = r 16)
    (stack : Span p.readable (regs 9) 24) (sa : (regs 9).toNat % 8 = 0)
    (inv : Text.Mapped (base + 0x2ab478#64) coreRV64InverseThree m)
    (read : DataAccess p.readable (base + 0x2ab478#64) 8)
    (start : readLE m (regs 9) 8 = a)
    (finish : readLE m (regs 9 + 8) 8 = a + BitVec.ofNat 64 (24 * n))
    (size : n ≤ 1000) (final : readLE m (sp + 208) 8 = regs 27)
    (balanced : readLE m (sp + 96) 8 = 0) :
    Returns p ⟨base + 1376, regs, m⟩ (fun t =>
      t.pc = r 1 ∧ GetOp.Restored r t.regs ∧ t.regs 10 = 1 ∧ t.mem = clearError (r 16) m) := by
  obtain ⟨next, run, held, first, second, err⟩ :=
    copyDone frame.image frame.exec frame.access frame.aligned frame.alt frame.last top gp tp
      error stack sa inv read start finish size final balanced
  exact Returns.prepend run (returns_success frame held first second err)

end BtcLean.Impl.ISA.RV64.Eval
