import BtcLean.Impl.ISA.RV64.EvalCountError
import BtcLean.Impl.ISA.RV64.EvalNopPrefix
import BtcLean.Impl.ISA.Spend.Nops

/-!
  # Failing the operation limit in the linked RV64 interpreter

  After 201 OP_NOPs the next counted opcode cannot execute. The
  suffix can be arbitrary within the script length limit.

  Checked claims:
  * Every opcode above OP_16 at this position causes a finite
    return with false and optional status 6.
  * Outside the two frames, the only changes are initialization
    and the optional status report.
  * The independent base interpreter reports the same error.
-/

namespace BtcLean.Impl.ISA.RV64.Eval

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64.Verify (report)
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {p : Permissions} {r : Nat → Word} {m : Memory}
  {base sp guard canary data stop : Word} {op : UInt8} {tail : List UInt8}

/-- A failed read or count check returns false to the caller with
only the two frames, initialization stores and selected status changed. -/
def Failed (code : Word) (r : Nat → Word) (m : Memory) (sp : Word) (t : State) : Prop :=
  t.pc = r 1 ∧ GetOp.Restored r t.regs ∧ t.regs 10 = 0 ∧
  ∃ heap, AfterRead r m heap sp ∧ t.mem = report heap (r 16) code

/-- The failed interpreter reports status 6 after initialization. -/
def OverCount (r : Nat → Word) (m : Memory) (sp : Word) (t : State) : Prop :=
  Failed 6 r m sp t

/-- An active reader with 201 operations already counted and an
opcode above OP_16 takes the count failure branch before dispatch.
The current opcode position may include earlier pushes. -/
theorem failCount {bytes : List UInt8} {t : State} {pos : Nat} {atByte : Word}
    {initial saved : Memory}
    (prog : Program p m base sp guard canary r data stop bytes)
    (decoded : DecodedAt base sp atByte stop pos 201 op r t)
    (frame : AfterRead r initial t.mem sp)
    (exit : ExitFrame p saved t.mem base sp guard canary r) (high : 96 < op.toNat) :
    Returns p t (OverCount r initial sp) := by
  obtain ⟨pc, rs, heap⟩ := t
  obtain ⟨site, ⟨top, gp, tp, _, _, err⟩, ok, ver, _, _, _, _, _, old,
    _, _, opcode, vec⟩ := decoded
  dsimp only at site top gp tp err ok ver old opcode vec frame exit
  subst pc
  have fits : 0 + 1408 ≤ coreRV64EvalScript.size := by decide +kernel
  have code := region_mapped exit.image 0 1408
  have fetch := region_span exit.exec.2 fits
  have safe := region_apart prog.ready.safe fits
  rw [BitVec.add_zero] at code fetch safe
  have ex : TextAccess p base body.size := ⟨exit.exec.1, fetch⟩
  have noData : (readLE heap (sp + 320) 8 - readLE heap (sp + 312) 8).toNat ≤ 520 := by
    have endPtr := vec.2.1
    rw [BitVec.add_assoc] at endPtr
    rw [vec.1, show readLE heap (sp + 320) 8 = 0 from endPtr]
    decide
  obtain ⟨⟨pc, regs, out⟩, over, dest, _, mem, keep⟩ :=
    charge (r := rs) (n := op.toNat) (count := 201) code (top.symm ▸ safe)
      (top.symm ▸ prog.access) (top.symm ▸ prog.write) (top.symm ▸ prog.aligned)
      ok ver (top.symm ▸ noData) (top.symm ▸ opcode) high (Nat.le_of_lt_succ op.toNat_lt)
      (top.symm ▸ old) (by decide) ex
  dsimp only at dest mem keep
  rw [ite_eq_right (by decide)] at dest
  rw [top] at mem
  subst pc out
  apply Returns.prepend over
  obtain ⟨before, after, path, ret, step, addr, restored, failed, status⟩ :=
    returns_countError (regs := regs) (exit.charge prog.ready.safe 201)
      ((keep 2 (by decide)).trans top) ((keep 3 (by decide)).trans gp)
      ((keep 4 (by decide)).trans tp) ((keep 19 (by decide)).trans err)
  exact ⟨before, after, path, ret, step, addr, restored, failed, _, frame.charge 201, status⟩

/-- Any opcode above OP_16 after 201 OP_NOPs in a base script within
the size limit causes the linked interpreter to return false with
SCRIPT_ERR_OP_COUNT. No external calls are needed. -/
theorem returns_overCount
    (prog : Program p m base sp guard canary r data stop (List.replicate 201 97 ++ op :: tail))
    (env : NopInputs p m r base sp)
    (apart : DisjointRead (sp + -112) 112 (r 11) 32)
    (readable : Span p.readable data (202 + tail.length))
    (size : 202 + tail.length ≤ 10000) (high : 96 < op.toNat) :
    Returns p ⟨base, r, m⟩ (OverCount r m sp) := by
  have len : (List.replicate 201 (97 : UInt8) ++ op :: tail).length = 202 + tail.length := by
    rw [List.length_append, List.length_replicate, List.length_cons]
    omega
  obtain ⟨t, run, decoded, frame, saved, exit⟩ :=
    afterNops (count := 201) (op := op) (tail := tail) prog env apart
      (by rw [len]; exact readable) (by rw [len]; exact size) rfl (by decide) (.inr (by omega))
  exact Returns.prepend run (failCount prog decoded frame exit high)

/-- The checked zero return agrees with the independent count error
for every represented initial stack depth within the limit. -/
theorem OverCount.refines {t : State} (failed : OverCount r m sp t)
    (flags : Script.Flags) (checker : Script.SignatureChecker) {stack : List (List UInt8)}
    (depth : stack.length ≤ 1000) (size : 202 + tail.length ≤ 10000) (high : 96 < op.toNat) :
    t.regs 10 = 0 ∧ Script.eval flags .base checker 0 (List.replicate 201 97 ++ op :: tail)
      stack = .error .opCount :=
  ⟨failed.2.2.1, Spend.eval_overCount flags checker tail high depth size⟩

end BtcLean.Impl.ISA.RV64.Eval
