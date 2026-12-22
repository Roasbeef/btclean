import BtcLean.Impl.ISA.X86.EvalTruncatedReturn

/-!
  # Rejecting a truncated first token in x86-64 EvalScript

  The reader test and interpreter RET occur in the same execution.
  Protection of caller reads includes the 96 bytes below EvalScript
  borrowed by the reader and its pushed link.

  Checked claims:
  * A truncation in the first token returns false without a runtime call.
  * The status is 15 when requested, and disjoint caller reads survive.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Truncated

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {f : Flags} {r : Nat → Word}
  {base sp fs err canary ret data stop : Word} {op : UInt8} {tail bytes : List UInt8}
  {s t : State}

/-- The linked failure test and checked RET return to the original
caller with the bad-opcode report as the last memory write. -/
def Path (p : Permissions) (base sp fs err ret data : Word) (bytes : List UInt8)
    (s t : State) : Prop :=
  ∃ test last, CheckedTrace p s test ∧ ReadFailure p s.mem base sp fs err ret data
    s.regs bytes test ∧ CheckedTrace p test last ∧
    firstDecode (parcels last.mem last.pc) 15 = some (.ret, 1) ∧ CheckedStep p last t ∧
    t.pc = ret ∧ t.fsBase = fs ∧ GetOp.Restored s.regs t.regs ∧ t.regs 0 = 0 ∧
    t.mem = writeError test.mem err

/-- A truncated first push reaches the original caller through the
checked interpreter with zero in RAX, for either status pointer choice. -/
theorem returns_truncated
    (prog : Program p m base sp fs err canary ret r data stop (op :: tail))
    (readable : UserSpan p.readable data (op :: tail).length)
    (small : (op :: tail).length ≤ 10000) (bad : Script.Token.read op tail = none) :
    ∃ t, Path p base sp fs err ret data (op :: tail) ⟨base, r, f, m, fs⟩ t := by
  obtain ⟨_, test, start, failed⟩ := first (f := f) prog readable small bad
  obtain ⟨pc, tls, bp, no, _, _, _, frame, _⟩ := id failed
  have result := retire (f := test.flags) frame bp no
  have site : (⟨base + 533, test.regs, test.flags, test.mem, fs⟩ : State) = test := by
    rw [← pc, ← tls]
  rw [site] at result
  obtain ⟨last, t, trace, retOp, step, done⟩ := result
  exact ⟨t, test, last, start, failed, trace, retOp, step, done⟩

/-- The complete interpreter execution needs only checked steps. -/
theorem Path.trace (h : Path p base sp fs err ret data bytes s t) : CheckedTrace p s t := by
  obtain ⟨_, _, before, _, after, _, step, _⟩ := h
  exact before.trans (after.tail step)

/-- The physical status slot contains SCRIPT_ERR_BAD_OPCODE. -/
theorem Path.status (h : Path p base sp fs err ret data bytes s t) (nz : err ≠ 0) :
    (readLE t.mem err 4).truncate 32 = 15 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, out⟩ := h
  rw [out, writeError, ite_eq_right nz, Btcd.RiscV.readLE_store32]
  rfl

/-- All reads outside the interpreter and reader frames, execution
data writes and optional error slot still see their original memory. -/
theorem Path.preserves {a : Word} {n : Nat} (h : Path p base sp fs err ret data bytes s t)
    (child : DisjointRead (sp - 96) 96 a n) (parent : DisjointRead sp 1848 a n)
    (safe : Outside err (s.regs 9) a n) :
    readLE t.mem a n = readLE s.mem a n := by
  obtain ⟨_, _, _, ⟨_, _, _, _, _, _, _, _, keep⟩, _, _, _, _, _, _, _, out⟩ := h
  rw [out, writeError_read safe.2.2, keep a n child parent, pending_read _ safe]

end BtcLean.Impl.ISA.X86.Eval.Truncated
