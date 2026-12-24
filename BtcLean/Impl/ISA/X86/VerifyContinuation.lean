import BtcLean.Impl.ISA.X86.VerifyPositiveData

/-!
  # Continuing the x86-64 verifier after a positive constant

  The verifier has saved the script pointer, witness pointer and
  flags. The interpreter may call the allocator twice. On return
  the remaining verifier code needs a smaller set of live locations.

  Checked claims:
  * The prevector and witness cursors survive both allocations.
  * The new stack bounds come from the interpreter result.
  * The original canary and return address still agree with the
    verifier's save area. Successful release responses yield a checked return.
-/

namespace BtcLean.Impl.ISA.X86.Verify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open Eval.Numeric (Success Both Effects)

set_option maxRecDepth 65536

variable {p : Permissions} {r : Nat → Word} {m : Memory}
  {base eval sp low fs canary ret ptr buf fresh a : Word} {n : Nat}
  {enabled empty p2sh : Bool} {live remaining : Word → Prop}
  {response : State → Option State} {s t u : State}

/-- Resources and live slots at entry to the locking script interpreter. -/
structure Continuation (p : Permissions) (live remaining : Word → Prop)
    (base sp low fs canary ret ptr : Word) (r : Nat → Word)
    (p2sh enabled empty : Bool) (m : Memory) : Prop where
  /-- The verifier retains only a subset of its live bytes during cleanup. -/
  subset : ∀ a, remaining a → live a
  /-- All verifier slots up to and including the caller link are initially live. -/
  frame : Span live sp 2640
  /-- The locking script is short and the template checks can run. -/
  tests : TemplateEnv p m base sp fs (r 6)
  /-- The initial stack is empty and the selection fields are set. -/
  inputs : TemplateInputs p m sp (r 6) ptr 0 0 p2sh enabled empty
  /-- The saved stack is empty too. -/
  copy : Backup m sp
  /-- The witness flag requires P2SH. -/
  flags : enabled = true → p2sh = true
  /-- The linked verifier through the witness check stays live. -/
  image : Span live base verdictCode.size
  /-- The P2SH helper stays live. -/
  p2shText : Span live (base + 0x265a0) coreAMD64IsPayToScriptHash.size
  /-- The witness helper stays live. -/
  witnessText : Span live (base + 0x26c60) coreAMD64IsWitnessProgram.size
  /-- The script object stays live outside the writable locations. -/
  script : Protected live low sp (r 9) (r 6) 32
  /-- The selected witness cursors stay live whenever used. -/
  witness : enabled = true → Protected live low sp (r 9) ptr 16
  /-- The saved caller and the delete target are ready. -/
  cleanup : Cleanup p remaining base sp fs canary ret r m
  /-- The helper frame avoids the thread's guard word. -/
  key : DisjointRead low 136 (fs + 40) 8
  /-- The optional status can be written and remains live. -/
  status : Status p sp (r 9)
  /-- The final optional status survives both releases. -/
  keep : r 9 ≠ 0 → Span remaining (r 9) 4

/-- Each executable symbol needed by the short template checks remains
mapped through the allocation calls. -/
theorem TemplateText.positive {code : Array (BitVec 8)}
    (h : TemplateText p s.mem sp a code) (reserve : Span live a code.size)
    (path : Both p live response eval low buf fresh s t) : TemplateText p t.mem sp a code :=
  ⟨path.mapped h.1 h.2.1 reserve, h.2⟩

variable (h : Continuation p live remaining base sp low fs canary ret ptr r
  p2sh enabled empty s.mem)
  (call : EvalCall base sp fs r 523 (r 6) 2304 s)
  (path : Both p live response eval low buf fresh s t)
  (effects : Effects live s.regs low sp (r 9) s.mem t.mem)

include h call path effects in
/-- The template checks can still read the script's original storage
mode and length after both allocation calls. -/
theorem Continuation.testsAfter : TemplateEnv p t.mem base sp fs (r 6) := by
  have old := h.tests
  obtain ⟨data, len, layout, bound⟩ := old.short
  refine ⟨old.text.positive h.image path, old.p2sh.positive h.p2shText path,
    old.witness.positive h.witnessText path, old.read, old.write, old.aligned,
    old.tls, old.key, old.size, old.safe, data, len, ?_, bound⟩
  have size := lockingRead call effects (h.script.field 28 4 (by decide))
  have addr : readLE t.mem (r 6) 8 = readLE s.mem (r 6) 8 := by
    simpa using lockingRead call effects (h.script.field 0 8 (by decide))
  unfold Storage
  erw [size, addr]
  exact layout

include call effects in
/-- After a successful push the interpreter provides new stack bounds
and preserves the original flags, witness cursors and script pointer. -/
theorem TemplateInputs.afterMain {stop limit : Word}
    (old : TemplateInputs p s.mem sp (r 6) ptr 0 0 p2sh enabled empty)
    (witness : enabled = true → Protected live low sp (r 9) ptr 16)
    (same : Fixed s.mem t.mem sp)
    (header : Output.Header t.mem (s.regs 7) fresh stop limit) :
    TemplateInputs p t.mem sp (r 6) ptr fresh stop p2sh enabled empty := by
  have dst := call.2.2.2.2.2.1
  rw [dst] at header
  have endPtr := header.2.1
  rw [BitVec.add_assoc] at endPtr
  refine ⟨?_, ?_, ?_, ?_, header.1, endPtr, ?_, ?_, old.away⟩
  · exact (same _ _ (by decide) (by decide) (by decide) (by decide)).trans old.script
  · rw [same _ _ (by decide) (by decide) (by decide) (by decide), old.slot]
  · rw [same _ _ (by decide) (by decide) (by decide) (by decide), old.mask]
  · rw [same _ _ (by decide) (by decide) (by decide) (by decide), old.clean]
  · exact (same _ _ (by decide) (by decide) (by decide) (by decide)).trans old.witness
  · intro yes
    exact (old.view yes).after fun i hi => lockingRead call effects ((witness yes).field i 8 hi)

include call effects in
/-- A single push installs one full header and preserves the
original flags, witness cursors and script pointer. -/
theorem TemplateInputs.afterEval
    (old : TemplateInputs p s.mem sp (r 6) ptr 0 0 p2sh enabled empty)
    (witness : enabled = true → Protected live low sp (r 9) ptr 16)
    (same : Fixed s.mem t.mem sp)
    (header : Output.Header t.mem (s.regs 7) fresh (fresh + 24) (fresh + 24)) :
    TemplateInputs p t.mem sp (r 6) ptr fresh (fresh + 24) p2sh enabled empty :=
  old.afterMain call effects witness same header

include h call effects in
/-- The verifier uses the stack bounds just produced by the interpreter
together with the original flags, witness cursors and script pointer. -/
theorem Continuation.inputsAfter
    (same : Fixed s.mem t.mem sp)
    (header : Output.Header t.mem (s.regs 7) fresh (fresh + 24) (fresh + 24)) :
    TemplateInputs p t.mem sp (r 6) ptr fresh (fresh + 24) p2sh enabled empty :=
  h.inputs.afterEval call effects h.witness same header

include call effects in
/-- When the interpreter preserves the live code and caller reads,
the saved registers, thread guard and link remain ready for cleanup. -/
theorem Cleanup.locking (old : Cleanup p remaining base sp fs canary ret r s.mem)
    (subset : ∀ a, remaining a → live a) (frame : Span live sp 2640)
    (key : DisjointRead low 136 (fs + 40) 8)
    (depth : sp = low + 136) (same : Fixed s.mem t.mem sp)
    (images : ∀ {a : Word} {code : Array (BitVec 8)}, Mapped a code s.mem →
      UserSpan p.executable a code.size → Span live a code.size → Mapped a code t.mem) :
    Cleanup p remaining base sp fs canary ret r t.mem := by
  have link : Protected live low sp (r 9) (sp + 2632#64) 8 := by
    refine ⟨frame.field 2632 8 (by decide), ?_, old.link.2.1⟩
    intro i hi
    rw [depth, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_comm low, BitVec.add_sub_cancel,
      BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat]
    change 136 ≤ (136 + (2632 + i % 2 ^ 64) % 2 ^ 64) % 2 ^ 64
    omega
  have tls : Protected live low sp (r 9) (fs + 40) 8 :=
    ⟨old.key.2.2.1.mono subset, key, old.key.2.1⟩
  exact ⟨⟨images old.code.1 old.code.2.1 (old.code.2.2.mono subset), old.code.2⟩,
    ⟨images old.release.1 old.release.2.1 (old.release.2.2.mono subset), old.release.2⟩,
    old.access, old.write, old.frame, old.aligned, old.stack,
    ⟨old.link.1, old.link.2.1, (lockingRead call effects link).trans old.link.2.2.1,
      old.link.2.2.2⟩,
    same.saved old.saved, old.key.1, old.key.2.1, old.key.2.2.1,
    (lockingRead call effects tls).trans old.key.2.2.2⟩

include h call path effects in
/-- Both allocation responses preserve the thread canary, return slot,
saved registers and code needed for deallocation and return. -/
theorem Continuation.cleanupAfter (depth : sp = low + 136) (same : Fixed s.mem t.mem sp) :
    Cleanup p remaining base sp fs canary ret r t.mem :=
  Cleanup.locking call effects h.cleanup h.subset h.frame h.key depth same
    (fun code ex span => path.mapped code ex span)

include h call path in
/-- A successful positive constant call and the linked true branch
supply all inputs to the short-script verdict and the two releases. -/
theorem Continuation.finish (depth : sp = low + 136)
    (done : Success p live s.regs s.mem low sp fs (r 9) (base + 523) n buf fresh t)
    (truth : TopChoice base sp fs (r 9) fresh (fresh + 24) t.mem true u)
    (runtime : ∀ start, CheckedTrace p u start → start.pc = base + 750 →
      Releases p remaining response base sp fresh buf 1 start) :
    ThroughCleanup p remaining response base sp fresh buf 1 u
      (Decided r remaining t.mem sp fs ret (finalCode (!enabled || empty))
        (!enabled || empty)) := by
  have item := positiveElement call done
  obtain ⟨_, _, _, _, _, alloc, header, _, kept⟩ := done
  have same := lockingFixed call kept h.status depth h.frame
  have tests := h.testsAfter call path kept
  have inputs := h.inputsAfter call kept same header
  have cleanup := h.cleanupAfter call path kept depth same
  have away := positiveApart (err := r 9) alloc h.frame (fun nz => (h.keep nz).mono h.subset)
  exact finishShort tests inputs h.flags truth cleanup h.status h.keep item away.1
    (same.backup h.copy) runtime

end BtcLean.Impl.ISA.X86.Verify
