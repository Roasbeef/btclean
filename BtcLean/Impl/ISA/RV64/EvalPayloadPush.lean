import BtcLean.Impl.ISA.RV64.EvalPayloadRelease

/-!
  # RV64 interpreter return after a final push

  When the final copy leaves at most 1,000 main stack elements, the interpreter
  checks the stack limit and the cursor. Success writes the optional
  status. The reader vector still owns its non-null buffer.

  Checked claims:
  * The linked caller frees the reader buffer at its actual capacity.
  * The caller returns true with the saved registers restored.
  * The delete response preserves the live memory after the status store.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Payload

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {p : Permissions} {regs r : Nat → Word} {base sp guard ptr canary a : Word}
  {heap m saved : Memory} {n : Nat} {live : Word → Prop}
  {response : State → Option State}

/-- With balanced conditionals and at most 1,000 main items, the interpreter
releases its reader at capacity, returns true and restores the caller. -/
theorem returns_boundedPush {count : Nat}
    (exec : TextAccess p base coreRV64EvalScript.size) (access : Span p.readable sp 1744)
    (caller : r 2 = sp + 1744) (link : r 1 &&& ~~~1 = r 1)
    (status : r 16 ≠ 0 → Output p sp (r 16) 4)
    (alt : readLE m (sp + 336) 8 = 0) (last : readLE m (sp + 344) 8 = 0)
    (save : Saved saved sp canary r)
    (image : Text.Mapped base coreRV64EvalScript m)
    (code : Span live base coreRV64EvalScript.size)
    (del : Text.Mapped (base + 0x20e1ae) coreRV64SizedDelete m)
    (fetch : TextAccess p (base + 0x20e1ae) coreRV64SizedDelete.size)
    (aligned : sp.toNat % 16 = 0) (slots : Span live sp 1744)
    (check : Canary p m base sp guard canary r)
    (cell : Span live (base + 0x6bba48#64) 8) (key : Span live guard 8)
    (same : ∀ off : Word, 1624 ≤ off.toNat → off.toNat + 8 ≤ 1744 →
      readLE m (sp + off) 8 = readLE saved (sp + off) 8)
    (top : regs 2 = sp) (gp : regs 3 = r 3) (tp : regs 4 = r 4) (error : regs 19 = r 16)
    (stack : Span p.readable (regs 9) 24) (sa : (regs 9).toNat % 8 = 0)
    (inv : Text.Mapped (base + 0x2ab478#64) coreRV64InverseThree m)
    (read : DataAccess p.readable (base + 0x2ab478#64) 8)
    (first : readLE m (regs 9) 8 = a) (finish : readLE m (regs 9 + 8) 8 = a + word (24 * count))
    (limit : count ≤ 1000)
    (final : readLE m (sp + 208) 8 = regs 27) (balanced : readLE m (sp + 96) 8 = 0)
    (start : readLE m (sp + 312) 8 = ptr) (nonzero : ptr ≠ 0)
    (cap : readLE m (sp + 328) 8 = ptr + word n)
    (runtime : Releases p live response base sp ptr n ⟨base + 1376, regs, m⟩) :
    ∃ back, ViaDelete p live response base sp ptr n ⟨base + 1376, regs, m⟩ back ∧
      Returns p back (fun t => t.pc = r 1 ∧ GetOp.Restored r t.regs ∧
        t.regs 10 = 1 ∧ Tokenizer.Keeps live (clearError (r 16) m) t.mem) := by
  have ready : sp.toNat % 8 = 0 := by omega
  obtain ⟨next, run, here, gp', tp', err⟩ :=
    copyDone (n := count) image exec access ready alt last top gp tp error
      stack sa inv read first finish limit final balanced
  obtain ⟨rs, success, held, global, thread, yes, cur, endAlt⟩ :=
    successReady image exec access ready alt last status here gp' tp' err
  have path := run.trans success
  have fits : 0 + 1408 ≤ coreRV64EvalScript.size := by decide +kernel
  have mapped := region_mapped image 0 1408
  have ex := region_span exec.2 fits
  have liveBody := region_span code fits
  rw [BitVec.add_zero] at mapped ex liveBody
  have bodyEx : TextAccess p base body.size := ⟨exec.1, ex⟩
  have safe (off : Word) (hi : off.toNat + 8 ≤ 1744) :
      readLE (clearError (r 16) m) (sp + off) 8 = readLE m (sp + off) 8 := by
    apply clearError_read
    intro h
    simpa using (status h).2.field off.toNat 8 hi
  obtain ⟨rd, value, gap, sep, valid, expected, outside, apart⟩ := check
  have intact : Canary p (clearError (r 16) m) base sp guard canary r :=
    ⟨rd, (clearError_read sep.2.2).trans value, gap, sep, valid,
      (clearError_read apart.2.2).trans expected, outside, apart⟩
  have result := returns_released path (CheckedTrace.mapped path mapped ex) bodyEx liveBody
    (CheckedTrace.mapped path del fetch.2) fetch access aligned slots caller link
    intact cell key save (fun off lo hi =>
      (safe off hi).trans (same off lo hi))
    held global thread cur endAlt ((safe _ (by decide)).trans start) nonzero
    ((safe _ (by decide)).trans cap) runtime
  rw [yes] at result
  exact result

/-- After a final copy into a one-element stack with balanced conditionals,
the interpreter returns true and restores its caller across the reader
release. The stack copy remains live when its storage is protected. -/
theorem returns_push
    (frame : ExitFrame p saved heap base sp guard canary r)
    (image : Text.Mapped base coreRV64EvalScript m)
    (code : Span live base coreRV64EvalScript.size)
    (del : Text.Mapped (base + 0x20e1ae) coreRV64SizedDelete m)
    (fetch : TextAccess p (base + 0x20e1ae) coreRV64SizedDelete.size)
    (aligned : sp.toNat % 16 = 0) (slots : Span live sp 1744)
    (check : Canary p m base sp guard canary r)
    (cell : Span live (base + 0x6bba48#64) 8) (key : Span live guard 8)
    (same : ∀ off : Word, 336 ≤ off.toNat → off.toNat + 8 ≤ 1744 →
      readLE m (sp + off) 8 = readLE heap (sp + off) 8)
    (top : regs 2 = sp) (gp : regs 3 = r 3) (tp : regs 4 = r 4) (error : regs 19 = r 16)
    (stack : Span p.readable (regs 9) 24) (sa : (regs 9).toNat % 8 = 0)
    (inv : Text.Mapped (base + 0x2ab478#64) coreRV64InverseThree m)
    (read : DataAccess p.readable (base + 0x2ab478#64) 8)
    (first : readLE m (regs 9) 8 = a) (finish : readLE m (regs 9 + 8) 8 = a + 24)
    (final : readLE m (sp + 208) 8 = regs 27) (balanced : readLE m (sp + 96) 8 = 0)
    (start : readLE m (sp + 312) 8 = ptr) (nonzero : ptr ≠ 0)
    (cap : readLE m (sp + 328) 8 = ptr + word n)
    (runtime : Releases p live response base sp ptr n ⟨base + 1376, regs, m⟩) :
    ∃ back, ViaDelete p live response base sp ptr n ⟨base + 1376, regs, m⟩ back ∧
      Returns p back (fun t => t.pc = r 1 ∧ GetOp.Restored r t.regs ∧
        t.regs 10 = 1 ∧ Tokenizer.Keeps live (clearError (r 16) m) t.mem) := by
  exact returns_boundedPush (count := 1) frame.exec frame.access frame.stack frame.link frame.out
    ((same 336 (by decide) (by decide)).trans frame.alt)
    ((same 344 (by decide) (by decide)).trans frame.last) frame.saved image code del fetch
    aligned slots check cell key
    (fun off lo hi => (same off (by omega) hi).trans (frame.kept off lo hi))
    top gp tp error stack sa inv read first finish (by decide) final balanced start nonzero
    cap runtime

end BtcLean.Impl.ISA.RV64.Eval.Payload
