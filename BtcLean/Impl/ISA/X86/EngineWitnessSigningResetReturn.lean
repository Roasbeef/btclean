import BtcLean.Impl.ISA.X86.EngineWitnessSigningResetAt

/-!
  # The SHA-256 Reset execution

  Checked claims:
  * The four constant stores and both counter clears reach the
    original driver with the exact independent initial state.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead storeLE readLE_store64)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (old live window separate outside interval)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {body : TxBody} {i n : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}
  {m heap scratch first second third fourth : Memory}
  {s t u v a b c d e f g j k x y z : State} {p : Permissions}

/-- The driver resumes from Reset with the checked receiver state. -/
structure ResetReturn (y z : State) : Prop where
  /-- The return uses the decoded RET and its real caller link. -/
  trace : Returns (hashAccess permissions) y (· = z)
  /-- The driver resumes immediately before looking up the writer. -/
  pc : z.pc = btcdAMD64DoubleHashRawBase + 69
  /-- The driver's own frame, thread and vector registers are intact. -/
  caller : z.regs 4 = driverSP + 8 ∧ z.regs 5 = driverSP + 104 ∧ z.regs 14 = 0x6000 ∧
    z.fsBase = y.fsBase ∧ z.regs 46 = 0 ∧ z.regs 47 = 0
  /-- The complete effect comprises two stack stores and six object stores. -/
  mem : z.mem = resetMemory (resetStack y.mem driverSP hashPtr)
  /-- The actual record holds the eight independent initial words. -/
  initial : HashInitial z.mem hashPtr

/-- The SHA-256 arm writes the packed constants and clears both
counters before returning through the link pushed by the driver. -/
theorem HashGrant.resetReturn (grant : HashGrant scratch k y) (state : HashState x y) :
    ∃ z, ResetReturn y z := by
  obtain ⟨a, arm⟩ := grant.resetAt state
  have img := state.methods.shaReset
  have access := grant.fresh.2.1
  rw [← arm.ptr] at access
  have mapped := Eval.preserve arm.trace img.1 img.2.1
  obtain ⟨_, b, fill, pc, sp, bp, gor, fs, l, h, ptr, mem⟩ :=
    resetStore (r := a.regs) (f := a.flags) (fs := a.fsBase) mapped img.2.1 access
  rw [← arm.pc] at fill
  rw [← ptr] at access
  obtain ⟨top, base, thread, seg, lo, hi⟩ := arm.caller
  obtain ⟨_, c, clear, addr, regs, tls, zero⟩ :=
    resetCounters (r := b.regs) (f := b.flags) (fs := b.fsBase)
      (Eval.preserve fill mapped img.2.1) img.2.1 access (l.trans lo) (h.trans hi)
  rw [← pc] at clear
  have out : c.mem = resetMemory (resetStack y.mem driverSP hashPtr) := by
    rw [zero, ptr, mem, arm.mem, arm.ptr]
    rfl
  have rsp : c.regs 4 = driverSP := by rw [regs, sp, top]
  have saved : readLE c.mem (c.regs 4) 8 = btcdAMD64DoubleHashRawBase + 69 := by
    rw [out, rsp, resetMemory_link]
  have trace := (arm.trace.trans fill).trans clear
  obtain ⟨last, z, tail, dec, step, target, stack, frame, g, s, low, high, _, done⟩ :=
    Execute.resetReturn (r := c.regs) (f := c.flags) (fs := c.fsBase)
      (Eval.preserve trace img.1 img.2.1) img.2.1
      (by rw [rsp]; exact readable (by decide)) saved
  rw [← addr] at tail
  refine ⟨z, ⟨last, z, trace.trans tail, dec, step, rfl⟩, target,
    ?_, done.trans out, by rw [done, out]; exact grant.initial⟩
  rw [rsp] at stack
  rw [regs] at frame g low high
  exact ⟨stack, frame.trans (bp.trans base), g.trans (gor.trans thread),
    s.trans (tls.trans (fs.trans seg)), low.trans (l.trans lo), high.trans (h.trans hi)⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
