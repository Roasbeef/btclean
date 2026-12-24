import BtcLean.Impl.ISA.X86.EvalStrictFailure
import BtcLean.Impl.ISA.X86.VerifyStackKept
import BtcLean.Impl.ISA.X86.VerifyStackRefusal

/-!
  # The x86-64 interpreter's return after a refusal

  A refused signature encoding ends the locking script. The interpreter
  releases its reader and returns zero to the verifier.

  Checked claims:
  * Control returns after the verifier's second interpreter call.
  * Only the link slot has changed and the caller's registers are restored.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.StackBackup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged (backup)
open BtcLean.Impl.ISA.RV64.VerifySplitFixture.StackBackup (cell area place cell_toNat area_toNat)
open VerifyWitness (sp)

set_option maxRecDepth 65536

open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages
open Core.SequencePool (headers reader)
open KeyHash (flagMemory)
open StackItems (Items)

variable {flags : Script.Flags} {sig pk key signature : List UInt8} {token : Script.Token}
  {items : Items} {m : Memory} {empty : Bool} {s c t w out : State}
  {capacity next cap : Nat}

/-- The interpreter's return with a failure. -/
structure Failed (cap : Nat) (w out : State) : Prop where
  /-- The interpreter releases its reader and returns. -/
  path : ∃ back, Eval.Payload.ViaDelete permissions (fun _ => True) respond
      coreAMD64EvalScriptBase sp (reader cap) cap w back ∧ Returns permissions back (· = out)
  /-- Control is at the instruction after the verifier's second call. -/
  pc : out.pc = coreAMD64VerifyScriptBase + 523
  /-- The thread base is unchanged. -/
  tls : out.fsBase = 0x6000
  /-- The result register reports the failure. -/
  failed : out.regs 0 = 0
  /-- Only the link slot has changed. -/
  reads : ∀ a k, a.toNat + k ≤ 2 ^ 64 → DisjointRead (sp - 8) 8 a k →
    readLE out.mem a k = readLE w.mem a k

/-- The refused opcode ends the interpreter's run. -/
theorem Refusal.abort (h : Refusal c w)
    (lock : Lock flags pk capacity items (flagMemory m empty sig pk) s)
    (at' : Handled flags pk token capacity items next s c t) (small : pk.length ≤ 10000)
    (pos : 0 < token.data.length) (size : token.data.length ≤ 520) :
    ∃ out, Failed token.data.length w out ∧ GetOp.Restored s.regs out.regs := by
  have frame := at'.point.frame
  have ex := evalEx
  have code := (opcodeCode (sig := sig) m empty small).after (heap := w.mem)
    fun a k hi => h.reads.static lock at' hi
  have branch := region_mapped code.text 13704 74
  have use := region_span ex (by decide +kernel : 13704 + 74 ≤ coreAMD64EvalScript.size)
  rw [← Eval.Checker.key_eq] at branch use
  obtain ⟨_, x, path, dest, tls, same, top, bp, no⟩ :=
    Eval.Strict.failReply (f := w.flags) (fs := w.fsBase) branch use rfl h.top h.frame.1
      (by
        have low := congrArg (BitVec.truncate 8) h.failed
        simpa [BitVec.truncate] using low)
  rw [VectorFrame.addZero] at path
  have start : (⟨coreAMD64EvalScriptBase + 13704, w.regs, w.flags, w.mem, w.fsBase⟩ : State)
      = w := by
    rw [← h.pc]
  rw [h.failed] at no
  have trace : CheckedTrace permissions w x := start ▸ path
  have reload := region_mapped code.text 14113 19
  have fetch := region_span ex (by decide +kernel : 14113 + 19 ≤ coreAMD64EvalScript.size)
  rw [← Eval.Strict.reload_eq] at reload fetch
  have alt := (h.reads.slot 320#64 8 (by decide) (by decide) (by decide) (by decide)).trans
    frame.alt
  have endAlt := (h.reads.slot 328#64 8 (by decide) (by decide) (by decide) (by decide)).trans
    frame.endAlt
  obtain ⟨_, y, more, site, thread, mem, rsp, rbp, cur, no, last⟩ :=
    Eval.Strict.failReload (f := x.flags) (fs := x.fsBase) reload fetch rfl top bp no
      (readable (by decide)) alt endAlt
  rw [VectorFrame.addZero, ← same] at more
  have start : (⟨coreAMD64EvalScriptBase + 14113, x.regs, x.flags, x.mem, x.fsBase⟩ : State)
      = x := by
    rw [← dest]
  have trace : CheckedTrace permissions w y := trace.trans (start ▸ more)
  have body := region_mapped code.text 0 2048
  have run := region_span ex (by decide +kernel : 0 + 2048 ≤ coreAMD64EvalScript.size)
  rw [BitVec.add_zero, ← Eval.body_eq] at body run
  have vec := at'.point.reader.1
  have nonnull : reader token.data.length ≠ 0 := by
    intro zero
    have := congrArg BitVec.toNat zero
    rw [Core.SequencePool.reader_nat pos size] at this
    simp at this
  have call := Eval.Payload.Excess.call (f := y.flags) (fs := y.fsBase)
    (n := token.data.length) body (readable (by decide)) (writable (by decide) (by decide))
    rsp rbp cur last no
    ((h.reads.slot 288#64 8 (by decide) (by decide) (by decide) (by decide)).trans vec.1)
    ((h.reads.slot 304#64 8 (by decide) (by decide) (by decide) (by decide)).trans vec.2.2)
    nonnull (by decide) run
  rw [← site, ← mem] at call
  obtain ⟨_, req, ask, pc, fs, stack, saved, value, arg, len, effect⟩ := call
  have link : readLE req.mem (sp - 8) 8 = coreAMD64EvalScriptBase + 1438 := by
    rw [effect, Scan.read_eight]
  have trace : CheckedTrace permissions w req := trace.trans ask
  have exec : UserSpan permissions.executable coreAMD64SizedDeleteBase coreAMD64SizedDelete.size :=
    executable (by decide) (by decide +kernel)
  have request : Eval.Payload.Request permissions coreAMD64EvalScriptBase sp
      (reader token.data.length) token.data.length w req :=
    ⟨trace, pc, by rw [pc]; exact Eval.preserve trace code.delete exec, by rw [pc]; exact exec,
      stack, by decide, readable (by decide), link, by decide, arg, nonnull, len⟩
  obtain ⟨back, reply, resume⟩ := readerRelease (fun _ => True) w req request
  have loc : back.pc = coreAMD64EvalScriptBase + 1438 := by rw [resume.1, stack, link]
  have all : ∀ a k, a.toNat + k ≤ 2 ^ 64 → DisjointRead (sp - 8) 8 a k →
      readLE back.mem a k = readLE w.mem a k := by
    intro a k fit gap
    rw [resume.2.2.2.2.read ⟨fit, fun _ _ => trivial⟩, effect, gap.read_store, mem]
  have field (off : Word) (fit : off.toNat + 8 ≤ 1984) (lo : 179 ≤ off.toNat) :
      readLE back.mem (sp + off) 8 = readLE c.mem (sp + off) 8 := by
    have loc : (sp + off).toNat = 0x275c0 + off.toNat := by
      rw [BitVec.toNat_add, show sp.toNat = 0x275c0 from rfl]
      omega
    have one : (sp - 8).toNat + 8 = 0x275c0 := by decide
    rw [all _ _ (by omega) (separate (by omega) (by omega) (by omega)),
      h.reads.slot off 8 (by omega) (by omega) (by omega) (by omega)]
  have guard : readLE back.mem (0x6000 + 40) 8 = readLE c.mem (0x6000 + 40) 8 := by
    rw [all _ _ (by decide) (separate (by decide) (by decide) (by decide)),
      h.reads _ _ (by decide) (separate (by decide) (by decide) (by decide))
        (separate (by decide) (by decide) (by decide))
        (separate (by decide) (by decide) (by decide))
        (separate (by decide) (by decide) (by decide))
        (separate (by decide) (by decide) (by decide))]
  have retained : Eval.Retained permissions back.mem sp 0x6000
      (0 + coreAMD64VerifyScriptBase + 523) s.regs := by
    obtain ⟨r5, r15, r14, r13, r12, r3, tlsRead, canary, linkRead, link, user⟩ := frame.saved
    simp (disch := decide) only [Eval.Retained, field, guard]
    exact ⟨r5, r15, r14, r13, r12, r3, tlsRead, canary, linkRead, link, user⟩
  have code := code.after (heap := back.mem) fun a k hi =>
    all a k (by omega) (separate (by decide) (by omega) (.inl (le_trans (by decide) hi.1)))
  have body := region_mapped code.text 0 2048
  rw [BitVec.add_zero, ← Eval.body_eq] at body
  have seg : back.fsBase = 0x6000 :=
    resume.2.2.1.trans (fs.trans (thread.trans (tls.trans h.tls)))
  have run := Eval.retireAfter (f := back.flags) false body (readable (by decide))
    lock.call.2.2.1 retained ((resume.2.2.2.1 5 (by decide)).trans saved)
    ((resume.2.2.2.1 14 (by decide)).trans value) run
  rw [← loc, ← seg] at run
  obtain ⟨before, out, trace, dec, final, pc, tls, restored, zero, held⟩ := run
  exact ⟨out, ⟨⟨back, ⟨req, request, reply, resume⟩, before, out, trace, dec, final, rfl⟩,
    by simpa using pc, tls.trans seg, zero, fun a k fit gap => by rw [held, all a k fit gap]⟩,
    restored⟩

/-- The run from the interpreter's entry to its failing return. -/
theorem Failed.quiet (h : Failed cap w out) (refused : Refusal c w)
    (lock : Lock flags pk capacity items m s)
    (at' : Handled flags pk token capacity items next s c t) : Quiet s.mem out.mem := by
  intro a k settled frame head record status
  rw [h.reads a k (by unfold Settled at settled; omega) (linkSlot frame)]
  exact refused.reads.quiet lock at' a k settled frame head record status

end BtcLean.Impl.ISA.X86.Verify.SequencePool.StackBackup
