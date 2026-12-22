import BtcLean.Impl.ISA.X86.VerifyTruncatedFrame
import BtcLean.Impl.ISA.X86.VerifyTruncatedBranch

/-!
  # A truncated unlocking push at the x86-64 verifier entry

  The first interpreter takes the scriptSig object passed by the
  caller, fails its first read and hands the untouched stack back
  to VerifyScript. No runtime or cryptographic service is needed.

  Checked claims:
  * A truncated push within the base script limit returns through
    the checked reader, interpreter and verifier.
  * The restored caller receives zero in RAX and status 15 if requested.
  * The verifier preserves all caller reads outside its write footprint.
-/

namespace BtcLean.Impl.ISA.X86.Verify.Truncated

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {bias sp fs canary ret data stop : Word} {s t : State}
  {op : UInt8} {tail bytes : List UInt8}

/-- The original unlocking call, interpreter failure and verifier
return form one linked execution with no external responses. -/
def Path (p : Permissions) (bias sp fs canary ret data : Word) (bytes : List UInt8)
    (s t : State) : Prop :=
  let base := bias + coreAMD64VerifyScriptBase
  ∃ entry back, CheckedTrace p s entry ∧
    UnlockingCall base sp fs canary s.regs s.mem entry ∧
    Eval.Truncated.Path p (bias + coreAMD64EvalScriptBase) sp fs (s.regs 9)
      (base + 324) data bytes entry back ∧
    Exit p base sp fs ret s.regs back t ∧ Preserves sp (s.regs 9) s.mem t.mem

/-- The linked path ends with a checked RET, with only checked
instruction steps from the verifier entry to that instruction. -/
theorem Path.checked (h : Path p bias sp fs canary ret data bytes s t) :
    ∃ last, CheckedTrace p s last ∧ firstDecode (parcels last.mem last.pc) 15 = some (.ret, 1) ∧
      CheckedStep p last t := by
  obtain ⟨_, _, before, _, failed, ⟨_, last, leave, _, _, _, _, _, trace, dec, step, _⟩, _⟩ := h
  exact ⟨last, before.trans (failed.trace.trans (leave.trans trace)), dec, step⟩

/-- The restored caller sees false, the original TLS base and
the bad-opcode error if the caller supplied a status pointer. -/
theorem Path.readback (h : Path p bias sp fs canary ret data bytes s t) :
    t.pc = ret ∧ t.fsBase = fs ∧ GetOp.Restored s.regs t.regs ∧ t.regs 0 = 0 ∧
    (s.regs 9 ≠ 0 → (readLE t.mem (s.regs 9) 4).truncate 32 = 15) ∧
    Preserves sp (s.regs 9) s.mem t.mem := by
  obtain ⟨_, _, _, _, failed, exit, kept⟩ := h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, addr, thread, saved, no, mem⟩ := exit
  exact ⟨addr, thread, saved, no, by rw [mem]; exact failed.status, kept⟩

/-- With the push-only gate clear, a readable unlocking script
whose first token is truncated takes the checked false return
through the actual first interpreter call. -/
theorem returns_truncated (ctx : Context p m bias sp fs (r 9) canary)
    (warm : WitnessReady p m bias sp) (stack : r 4 = sp + 2632)
    (link : Link p m sp (r 9) ret) (off : r 1 &&& 32 = 0)
    (unlock : Locking p m (bias + coreAMD64EvalScriptBase) sp (r 9) fs (r 7)
      data stop (op :: tail))
    (readable : UserSpan p.readable data (op :: tail).length)
    (small : (op :: tail).length ≤ 10000) (bad : Script.Token.read op tail = none) :
    ∃ t, Path p bias sp fs canary ret data (op :: tail)
      ⟨bias + coreAMD64VerifyScriptBase, r, f, m, fs⟩ t := by
  obtain ⟨_, entry, before, start⟩ := reachUnlocking (f := f) ctx warm stack off
  have prog := unlock.forCall ctx before start.2.1 start.1 (.inl rfl)
    (ctx.exec.2 324 (by decide +kernel)).1
  obtain ⟨loc, tls, top, bp, _⟩ := start.1
  rw [eval_location] at loc
  have initial : (⟨bias + coreAMD64EvalScriptBase, entry.regs, entry.flags,
      entry.mem, fs⟩ : State) = entry := by rw [← loc, ← tls]
  have result := Eval.Truncated.returns_truncated (f := entry.flags) prog readable small bad
  rw [initial] at result
  obtain ⟨back, failed⟩ := result
  obtain ⟨saved, empty, retained⟩ := frame ctx.status start failed
  have code := Eval.preserve (before.trans failed.trace) ctx.text ctx.exec
  have value := (retained _ _ unlock.reader.key.2.1 ctx.away).trans ctx.value
  obtain ⟨_, _, _, _, _, _, _, pc, thread, restored, no, _⟩ := id failed
  obtain ⟨rsp, _, rbp, _⟩ := restored
  rw [top, BitVec.add_assoc] at rsp
  obtain ⟨out, exit⟩ := finish code ctx.read ctx.tls value stack (retained.link link) saved
    pc thread rsp (rbp.trans bp) no empty ctx.exec
  refine ⟨out, entry, back, before, start, failed, exit, ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, same⟩ := exit
  rw [same]
  exact retained

end BtcLean.Impl.ISA.X86.Verify.Truncated
