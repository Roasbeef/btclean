import BtcLean.Impl.ISA.RV64.EvalCopyCall
import BtcLean.Impl.ISA.TokenizerImages

/-!
  # Releasing the RV64 interpreter's reader buffer

  A successful push copies its payload into a new stack element.
  EvalScript still owns the original buffer and must release it
  before returning. The external call can overwrite the freed bytes.

  Checked claims:
  * The linked target is sized delete at the interpreter's load bias.
  * The request supplies the reader address and its capacity in bytes.
  * After the response, the linked epilogue checks the guard and
    restores the original caller with the precomputed result.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Payload

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {p : Permissions} {regs r : Nat → Word} {base sp guard ptr canary : Word}
  {heap m saved : Memory} {n : Nat} {live : Word → Prop}
  {response : State → Option State} {s : State}

/-- The immediate used by the linked call selects the pinned sized delete. -/
theorem releaseTarget (bias : Word) :
    bias + coreRV64EvalScriptBase + 0x20e1ae = bias + coreRV64SizedDeleteBase := by
  rw [BitVec.add_assoc]
  rfl

/-- With the alternate stack empty and a non-null reader allocation,
the interpreter passes the original address and capacity to sized delete. -/
theorem release (mapped : Text.Mapped base body heap)
    (access : Span p.readable sp 1744) (aligned : sp.toNat % 8 = 0)
    (top : regs 2 = sp) (cur : regs 26 = 0) (last : regs 25 = 0)
    (start : readLE heap (sp + 312) 8 = ptr) (nonzero : ptr ≠ 0)
    (cap : readLE heap (sp + 328) 8 = ptr + word n)
    (ex : TextAccess p base body.size) :
    CheckedArrives p ⟨base + 538, regs, heap⟩ (fun t =>
      t.pc = base + 0x20e1ae ∧ t.regs 1 = base + 606 ∧ t.regs 2 = sp ∧
      t.regs 3 = regs 3 ∧ t.regs 4 = regs 4 ∧ t.regs 8 = regs 8 ∧
      t.regs 10 = ptr ∧ t.regs 11 = word n ∧ t.mem = heap) := by
  rv_block mapped
  rw [cur, last, ite_eq_left (by decide)]
  rv_block mapped
  rw [last, ite_eq_left (by decide)]
  rv_block mapped
  rw [top]
  refine ⟨Spend.rvSlot access aligned (by decide) (by decide) (by decide), ?_⟩
  rw [start, ite_eq_right (by simpa using nonzero)]
  rv_block mapped
  rw [top, cap, BitVec.add_comm ptr, BitVec.add_sub_cancel, Guard.aligned_add ex.1 (by decide)]
  exact ⟨Spend.rvSlot access aligned (by decide) (by decide) (by decide), _,
    .refl, rfl, rfl, top, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The checked path reaches the pinned delete with an aligned stack,
the reader allocation, its exact capacity and the linked continuation. -/
def Request (p : Permissions) (base sp ptr : Word) (n : Nat) (s t : State) : Prop :=
  CheckedTrace p s t ∧ t.pc = base + 0x20e1ae ∧
    Text.Mapped t.pc coreRV64SizedDelete t.mem ∧ TextAccess p t.pc coreRV64SizedDelete.size ∧
    t.regs 1 = base + 606 ∧ t.regs 2 = sp ∧ sp.toNat % 16 = 0 ∧
    t.regs 10 = ptr ∧ ptr ≠ 0 ∧ t.regs 11 = word n

/-- The external contract covers a single reached delete. It retains
the caller's live bytes and required registers, with no verdict premise. -/
def Releases (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (base sp ptr : Word) (n : Nat) (s : State) : Prop :=
  ∀ call, Request p base sp ptr n s call →
    ∃ back, response call = some back ∧ GetOp.Resumes live call back

/-- The trace includes the call and exactly one external response. -/
def ViaDelete (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (base sp ptr : Word) (n : Nat) (s t : State) : Prop :=
  ∃ call, Request p base sp ptr n s call ∧ response call = some t ∧ GetOp.Resumes live call t

/-- The interpreter frees its reader buffer and recovers the caller's
saved registers and precomputed result, even if the freed bytes change. -/
theorem returns_released
    (path : CheckedTrace p s ⟨base + 538, regs, heap⟩)
    (mapped : Text.Mapped base body heap) (ex : TextAccess p base body.size)
    (code : Span live base body.size)
    (del : Text.Mapped (base + 0x20e1ae) coreRV64SizedDelete heap)
    (fetch : TextAccess p (base + 0x20e1ae) coreRV64SizedDelete.size)
    (access : Span p.readable sp 1744) (aligned : sp.toNat % 16 = 0)
    (frame : Span live sp 1744) (stack : r 2 = sp + 1744) (link : r 1 &&& ~~~1 = r 1)
    (check : Canary p heap base sp guard canary r)
    (cell : Span live (base + 0x6bba48#64) 8) (key : Span live guard 8)
    (save : Saved saved sp canary r)
    (kept : ∀ off : Word, 1624 ≤ off.toNat → off.toNat + 8 ≤ 1744 →
      readLE heap (sp + off) 8 = readLE saved (sp + off) 8)
    (top : regs 2 = sp) (gp : regs 3 = r 3) (tp : regs 4 = r 4)
    (cur : regs 26 = 0) (last : regs 25 = 0)
    (start : readLE heap (sp + 312) 8 = ptr) (nonzero : ptr ≠ 0)
    (cap : readLE heap (sp + 328) 8 = ptr + word n)
    (runtime : Releases p live response base sp ptr n s) :
    ∃ back, ViaDelete p live response base sp ptr n s back ∧
      Returns p back (fun t => t.pc = r 1 ∧ GetOp.Restored r t.regs ∧
        t.regs 10 = regs 8 ∧ Tokenizer.Keeps live heap t.mem) := by
  have align : sp.toNat % 8 = 0 := by omega
  obtain ⟨⟨pc, rs, mem⟩, run, loc, ret, stk, first, second, result, arg, size, same⟩ :=
    release mapped access align top cur last start nonzero cap ex
  dsimp only at loc ret stk first second result arg size same
  subst pc mem
  have ask : Request p base sp ptr n s ⟨base + 0x20e1ae, rs, heap⟩ :=
    ⟨path.trans run, rfl, del, fetch, ret, stk, aligned, arg, nonzero, size⟩
  obtain ⟨⟨addr, next, out⟩, reply, keptABI⟩ := runtime _ ask
  have location := keptABI.1.trans ret
  dsimp only at location
  subst addr
  refine ⟨_, ⟨_, ask, reply, keptABI⟩, ?_⟩
  obtain ⟨_, restore, stable⟩ := keptABI
  change Tokenizer.Keeps live heap out at stable
  obtain ⟨read, value, _, _, valid, expected, _⟩ := check
  have words (off : Word) (hi : off.toNat + 8 ≤ 1744) :
      readLE out (sp + off) 8 = readLE heap (sp + off) 8 :=
    stable.read (by simpa using frame.field off.toNat 8 hi)
  obtain ⟨before, after, trace, end', step, dest, held, val, eq⟩ :=
    retireAfter (regs := next) (stable.mapped code mapped) access align stack link read
      ((stable.read cell).trans value) valid ((stable.read key).trans expected) save
      (fun off lo hi => (words off hi).trans (kept off lo hi))
      ((restore _ (by decide)).trans stk) ((restore _ (by decide)).trans (first.trans gp))
      ((restore _ (by decide)).trans (second.trans tp)) ex
  exact ⟨before, after, trace, end', step, dest, held,
    val.trans ((restore _ (by decide)).trans result), eq.symm ▸ stable⟩

end BtcLean.Impl.ISA.RV64.Eval.Payload
