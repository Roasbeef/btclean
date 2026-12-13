import BtcLean.Impl.ISA.RV64.EvalLimit
import BtcLean.Impl.ISA.RV64.VerifyPolicy
import BtcLean.Impl.ISA.RV64.EvalReturn

/-!
  # The RV64 interpreter success path after the last opcode

  The last conditional test jumps to a separate portion of EvalScript.
  Its two destinations reload the alternate stack and record success.
  One of them also writes SCRIPT_ERR_OK to the supplied error pointer.

  Checked claims:
  * Cleanup returns s0 and preserves the recorded status for any code.
  * The pointer selects the linked path and the only write is optional.
  * When the two work vectors have no storage, the interpreter restores
    its caller and returns true through the compressed return.
-/

namespace BtcLean.Impl.ISA.RV64.Eval

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages

set_option maxRecDepth 65536

private def successWindow := isa_region coreRV64EvalScript 11122 12

/-- The error pointer test and both jumps back to the interpreter epilogue. -/
def successCode := successWindow.val

/-- The success branch targets offset 11122 of the pinned interpreter. -/
theorem successCode_eq : successCode = region coreRV64EvalScript 11122 12 :=
  successWindow.property

variable {p : Permissions} {r regs : Nat → Word} {m heap : Memory}
  {base sp guard canary err a : Word} {n : Nat}

/-- The error pointer chooses between the two jumps. Both preserve registers and memory. -/
theorem chooseSuccess (mapped : Text.Mapped base successCode m)
    (ex : TextAccess p base successCode.size) (r : Nat → Word) :
    CheckedTrace p ⟨base, r, m⟩
      ⟨if r 19 = 0 then base + -10044 else base + -9996, r, m⟩ := by
  suffices CheckedArrives p ⟨base, r, m⟩ (fun t =>
      t = ⟨if r 19 = 0 then base + -10044 else base + -9996, r, m⟩) by
    obtain ⟨_, trace, rfl⟩ := this
    exact trace
  rw [← BitVec.add_zero base]
  rv_block mapped
  by_cases absent : r 19 = 0
  · rw [ite_eq_left (by simpa using absent), ite_eq_left absent]
    rv_block mapped
    exact ⟨_, .refl, rfl⟩
  · rw [ite_eq_right (by simpa using absent), ite_eq_right absent]
    rv_block mapped
    exact ⟨_, .refl, rfl⟩

/-- Success clears the four-byte error field if the caller supplied it. -/
def clearError (err : Word) (m : Memory) : Memory :=
  if err = 0 then m else storeLE 4 m err 0

/-- The optional success store preserves disjoint reads. -/
theorem clearError_read (safe : err ≠ 0 → DisjointRead err 4 a n) :
    readLE (clearError err m) a n = readLE m a n := by
  by_cases absent : err = 0
  · rw [clearError, ite_eq_left absent]
  · rw [clearError, ite_eq_right absent, (safe absent).read_store]

/-- The interpreter reloads the empty alternate stack and places true
in s0, with only the optional error write visible in memory. -/
theorem recordSuccess (mapped : Text.Mapped base body m)
    (access : Span p.readable (r 2) 1744) (aligned : (r 2).toNat % 8 = 0)
    (alt : readLE m (r 2 + 336) 8 = 0) (last : readLE m (r 2 + 344) 8 = 0)
    (out : r 19 ≠ 0 → DataAccess p.writable (r 19) 4)
    (ex : TextAccess p base body.size) :
    CheckedArrives p ⟨if r 19 = 0 then base + 1078 else base + 1126, r, m⟩ (fun t =>
      t.pc = base + 538 ∧ t.regs 2 = r 2 ∧ t.regs 3 = r 3 ∧ t.regs 4 = r 4 ∧
      t.regs 8 = 1 ∧ t.regs 26 = 0 ∧ t.regs 25 = 0 ∧ t.mem = clearError (r 19) m) := by
  by_cases absent : r 19 = 0
  · rw [ite_eq_left absent, clearError, ite_eq_left absent]
    rv_block mapped
    refine ⟨Spend.rvSlot access aligned (by decide) (by decide) (by decide),
      Spend.rvSlot access aligned (by decide) (by decide) (by decide), ?_⟩
    exact ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, alt, last, rfl⟩
  · rw [ite_eq_right absent, clearError, ite_eq_right absent]
    rv_block mapped
    refine ⟨Spend.rvSlot access aligned (by decide) (by decide) (by decide),
      Spend.rvSlot access aligned (by decide) (by decide) (by decide), out absent, ?_⟩
    have now : Text.Mapped base body (storeLE 4 m (r 19) 0) := by
      intro i hi
      exact ((out absent).2.store_outside (p.protectedCode _ (ex.2.2 i hi)) m 0).trans
        (mapped i hi)
    rv_block now
    exact ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, alt, last, rfl⟩

/-- An even, nonempty instruction range inherits the mapping and fetch
permissions of the loaded interpreter. -/
theorem executableWindow {code : Array (BitVec 8)} {off len : Nat}
    (image : Text.Mapped base coreRV64EvalScript m)
    (ex : TextAccess p base coreRV64EvalScript.size)
    (eq : code = region coreRV64EvalScript off len) (even : off % 2 = 0)
    (pos : 0 < len) (fits : off + len ≤ coreRV64EvalScript.size) :
    Text.Mapped (base + BitVec.ofNat 64 off) code m ∧
    TextAccess p (base + BitVec.ofNat 64 off) code.size := by
  subst code
  refine ⟨region_mapped image off len, ?_, region_span ex.2 fits⟩
  obtain ⟨aligned, bound, _⟩ := ex
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show off < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show base.toNat + off < 2 ^ 64 by omega), Nat.add_mod, aligned, even]

/-- The caller state and interpreter memory at the final stack test.
Only the saved registers and guard must still agree with the prologue.
The main stack and any allocations can have changed. -/
structure ExitFrame (p : Permissions) (m heap : Memory) (base sp guard canary : Word)
    (r : Nat → Word) : Prop where
  /-- The linked interpreter remains loaded. -/
  image : Text.Mapped base coreRV64EvalScript heap
  /-- The interpreter is executable. -/
  exec : TextAccess p base coreRV64EvalScript.size
  /-- The private frame is readable. -/
  access : Span p.readable sp 1744
  /-- The stack admits aligned word loads. -/
  aligned : sp.toNat % 8 = 0
  /-- The private frame ends at the caller's stack pointer. -/
  stack : r 2 = sp + 1744
  /-- The caller's return address has its low bit clear. -/
  link : r 1 &&& ~~~1 = r 1
  /-- The guard pointer and word survive the optional error write. -/
  check : Canary p heap base sp guard canary r
  /-- The prologue saved the caller's registers and a copy of the guard. -/
  saved : Saved m sp canary r
  /-- All words in the save area agree with the prologue. -/
  kept : ∀ off : Word, 1624 ≤ off.toNat → off.toNat + 8 ≤ 1744 →
    readLE heap (sp + off) 8 = readLE m (sp + off) 8
  /-- A supplied error field is writable and outside the interpreter frame. -/
  out : r 16 ≠ 0 → Output p sp (r 16) 4
  /-- The alternate stack has no allocation. -/
  alt : readLE heap (sp + 336) 8 = 0
  /-- The alternate stack has no live entries. -/
  last : readLE heap (sp + 344) 8 = 0
  /-- The push-data vector has no backing allocation to release. -/
  empty : readLE heap (sp + 312) 8 = 0

/-- Writing the optional interpreter status preserves every disjoint read. -/
theorem statusRead {code : Word} (safe : err ≠ 0 → DisjointRead err 4 a n) :
    readLE (Verify.report m err code) a n = readLE m a n := by
  by_cases absent : err = 0
  · rw [Verify.report, ite_eq_left absent]
  · rw [Verify.report, ite_eq_right absent, (safe absent).read_store]

/-- With empty work vectors, the epilogue returns the value in s0 and
preserves the optional four-byte status written on either branch. -/
theorem retireStatus {code : Word} (frame : ExitFrame p m heap base sp guard canary r)
    (mapped : Text.Mapped base body (Verify.report heap (r 16) code))
    (ex : TextAccess p base body.size)
    (top : regs 2 = sp) (gp : regs 3 = r 3) (tp : regs 4 = r 4)
    (cur : regs 26 = 0) (last : regs 25 = 0) :
    Returns p ⟨base + 538, regs, Verify.report heap (r 16) code⟩ (fun t =>
      t.pc = r 1 ∧ GetOp.Restored r t.regs ∧ t.regs 10 = regs 8 ∧
      t.mem = Verify.report heap (r 16) code) := by
  obtain ⟨cell, ptr, _, sep, valid, value, _, apart⟩ := frame.check
  have safe (off : Word) (hi : off.toNat + 8 ≤ 1744) :
      readLE (Verify.report heap (r 16) code) (sp + off) 8 = readLE heap (sp + off) 8 := by
    apply statusRead
    intro h
    simpa using (frame.out h).2.field off.toNat 8 hi
  exact retire mapped frame.access frame.aligned frame.stack frame.link cell
    ((statusRead sep.2.2).trans ptr) valid ((statusRead apart.2.2).trans value)
    frame.saved (fun off lo hi => (safe off hi).trans (frame.kept off lo hi))
    top gp tp cur last ((safe _ (by decide)).trans frame.empty) ex

/-- At a successful final test the interpreter writes the optional
status and reaches cleanup with true in s0 and an empty alternate stack. -/
theorem successReady (image : Text.Mapped base coreRV64EvalScript heap)
    (ex : TextAccess p base coreRV64EvalScript.size)
    (access : Span p.readable sp 1744) (aligned : sp.toNat % 8 = 0)
    (alt : readLE heap (sp + 336) 8 = 0) (last : readLE heap (sp + 344) 8 = 0)
    (out : r 16 ≠ 0 → Output p sp (r 16) 4)
    (top : regs 2 = sp) (gp : regs 3 = r 3) (tp : regs 4 = r 4) (error : regs 19 = r 16) :
    ∃ rs, CheckedTrace p ⟨base + 11122, regs, heap⟩
        ⟨base + 538, rs, clearError (r 16) heap⟩ ∧
      rs 2 = sp ∧ rs 3 = r 3 ∧ rs 4 = r 4 ∧ rs 8 = 1 ∧ rs 26 = 0 ∧ rs 25 = 0 := by
  obtain ⟨code, exec⟩ :=
    executableWindow image ex successCode_eq (by decide) (by decide) (by decide +kernel)
  have choose := chooseSuccess code exec regs
  simp only [BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd] at choose
  have fits : 0 + 1408 ≤ coreRV64EvalScript.size := by decide +kernel
  have mapped := region_mapped image 0 1408
  have fetch := region_span ex.2 fits
  rw [BitVec.add_zero] at mapped fetch
  have bodyEx : TextAccess p base body.size := ⟨ex.1, fetch⟩
  have write : regs 19 ≠ 0 → DataAccess p.writable (regs 19) 4 := by
    rw [error]
    exact fun h => (out h).1
  obtain ⟨⟨pc, rs, mem⟩, run, addr, held, gp', tp', yes, cur, endAlt, same⟩ :=
    recordSuccess mapped (top.symm ▸ access) (top.symm ▸ aligned)
      (top.symm ▸ alt) (top.symm ▸ last) write bodyEx
  dsimp only at addr held gp' tp' yes cur endAlt same
  rw [error] at same
  subst pc mem
  exact ⟨rs, choose.trans run, held.trans top, gp'.trans gp, tp'.trans tp, yes, cur, endAlt⟩

/-- Given the interpreter's intact save area and both empty work vectors,
the balanced exit returns true to the original caller. Its only write is
the optional SCRIPT_ERR_OK. -/
theorem returns_success (frame : ExitFrame p m heap base sp guard canary r)
    (top : regs 2 = sp) (gp : regs 3 = r 3) (tp : regs 4 = r 4) (error : regs 19 = r 16) :
    Returns p ⟨base + 11122, regs, heap⟩ (fun t =>
      t.pc = r 1 ∧ GetOp.Restored r t.regs ∧ t.regs 10 = 1 ∧ t.mem = clearError (r 16) heap) := by
  obtain ⟨rs, run, held, first, second, yes, cur, endAlt⟩ :=
    successReady frame.image frame.exec frame.access frame.aligned frame.alt frame.last
      frame.out top gp tp error
  apply Returns.prepend run
  have fits : 0 + 1408 ≤ coreRV64EvalScript.size := by decide +kernel
  have mapped := region_mapped frame.image 0 1408
  have fetch := region_span frame.exec.2 fits
  rw [BitVec.add_zero] at mapped fetch
  have bodyEx : TextAccess p base body.size := ⟨frame.exec.1, fetch⟩
  have result := retireStatus (code := 0) frame (run.mapped mapped bodyEx.2) bodyEx
    held first second cur endAlt
  rw [yes] at result
  exact result

/-- A final balanced iteration with at most 1000 main stack entries and
no allocated work vectors passes the limit test and returns success.
The caller recovers every saved register and the optional status is zero. -/
theorem returns_last (frame : ExitFrame p m heap base sp guard canary r)
    (top : regs 2 = sp) (gp : regs 3 = r 3) (tp : regs 4 = r 4) (error : regs 19 = r 16)
    (stack : Span p.readable (regs 9) 24) (sa : (regs 9).toNat % 8 = 0)
    (inv : Text.Mapped (base + 0x2ab478#64) coreRV64InverseThree heap)
    (read : DataAccess p.readable (base + 0x2ab478#64) 8)
    (start : readLE heap (regs 9) 8 = a)
    (finish : readLE heap (regs 9 + 8) 8 = a + BitVec.ofNat 64 (24 * n))
    (size : n ≤ 1000) (final : readLE heap (sp + 208) 8 = regs 27)
    (balanced : readLE heap (sp + 96) 8 = 0) :
    Returns p ⟨base + 460, regs, heap⟩ (fun t =>
      t.pc = r 1 ∧ GetOp.Restored r t.regs ∧ t.regs 10 = 1 ∧ t.mem = clearError (r 16) heap) := by
  obtain ⟨code, exec⟩ :=
    executableWindow frame.image frame.exec limitCode_eq (by decide) (by decide) (by decide +kernel)
  have addr : base + BitVec.ofNat 64 460 + 0x2ab2ac#64 = base + 0x2ab478#64 := by
    rw [BitVec.add_assoc]
    rfl
  obtain ⟨⟨pc, rs, mem⟩, run, target, same, held, gp', tp', err⟩ :=
    exhausted code (top.symm ▸ frame.access) (top.symm ▸ frame.aligned) stack sa
      (addr.symm ▸ inv) (addr.symm ▸ read) start finish (top.symm ▸ frame.alt)
      (top.symm ▸ frame.last) size (top.symm ▸ final) (top.symm ▸ balanced) exec
  dsimp only at target same held gp' tp' err
  rw [BitVec.add_assoc] at target
  subst pc mem
  exact Returns.prepend run (returns_success frame (held.trans top) (gp'.trans gp)
    (tp'.trans tp) (err.trans error))

end BtcLean.Impl.ISA.RV64.Eval
