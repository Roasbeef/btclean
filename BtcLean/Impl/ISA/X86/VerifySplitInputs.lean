import BtcLean.Impl.ISA.X86.VerifySplitBranch

/-!
  # The first x86-64 interpreter entry for a data push

  At the first call the verifier passes scriptSig in RSI, the
  execution record at offset 2,176 and the link at +324. Use the
  caller's existing live frame and heap resources for that call.

  Checked claims:
  * The first push starts with an empty header and a readable script.
  * A multi-byte push retains the resolved memmove import.
-/

namespace BtcLean.Impl.ISA.X86.Verify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {base bias sp low fs canary move fresh ptr buf data stop : Word}
  {live remaining : Word → Prop} {response : State → Option State} {s t u : State}
  {op : UInt8} {tail bytes : List UInt8} {token : Script.Token}

/-- The original bulk-copy import remains available at the first
call, outside the unlocking execution record. -/
theorem PushLibrary.unlocking {n : Nat}
    (h : PushLibrary p live response bias move sp low (r 9) s.mem n)
    (path : CheckedTrace p s t)
    (start : UnlockingCall (bias + coreAMD64VerifyScriptBase) sp fs canary r s.mem t) :
    Eval.Payload.Library p live response bias move sp low (r 9) t.regs t.mem n := by
  intro many
  obtain ⟨⟨mapped, exec, access, value, bit⟩, code, ⟨slot, gap, safe⟩, runtime⟩ := h many
  obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, output, _⟩, kept, _⟩ := start
  refine ⟨⟨Eval.preserve path mapped exec, exec, access, (kept _ _ safe).trans value, bit⟩,
    code, slot, gap, ⟨stackPrefix safe.1 (by decide), ?_⟩, runtime⟩
  rw [output]
  exact outside_outputs safe (.inl rfl)

/-- The checked unlocking call exposes the original program and
empty stack whenever the minimal-data policy bit is clear. -/
theorem Zero.unlockAdmitted
    (h : Zero p live remaining s.mem bias sp low fs canary r)
    (ctx : Context p s.mem bias sp fs (r 9) canary)
    (off : (r 1).truncate 32 &&& 64 = 0)
    (unlock : Locking p s.mem (bias + coreAMD64EvalScriptBase) sp (r 9) fs (r 7) data stop bytes)
    (span : Span live data bytes.length) (gap : DisjointRead low 136 data bytes.length)
    (read : UserSpan p.readable data bytes.length)
    (reader : Span live (bias + coreAMD64EvalScriptBase + 0xd3b0)
      TokenizerImages.coreAMD64GetOp.size)
    (path : CheckedTrace p s t)
    (start : UnlockingCall (bias + coreAMD64VerifyScriptBase) sp fs canary r s.mem t) :
    Eval.Program p t.mem (bias + coreAMD64EvalScriptBase) sp fs (r 9) canary
      (bias + coreAMD64VerifyScriptBase + 324) t.regs data stop bytes ∧
    Eval.Payload.Inputs p live t.mem t.regs (bias + coreAMD64EvalScriptBase) sp low fs
      (r 9) canary data bytes.length ∧
    Output.Header t.mem (t.regs 7) 0 0 0 ∧ Eval.Outside (r 9) (t.regs 9) (t.regs 7) 24 ∧
    (t.regs 2).truncate 32 &&& 64 = 0 ∧
    (⟨bias + coreAMD64EvalScriptBase, t.regs, t.flags, t.mem, fs⟩ : State) = t := by
  obtain ⟨args, keep, _, _, main, _⟩ := start
  have prog := unlock.forCall ctx path keep args (.inl rfl) (ctx.exec.2 324 (by decide +kernel)).1
  obtain ⟨pc, tls, _, _, _, dst, _, bits, _, _, output, _⟩ := args
  rw [eval_location] at pc
  refine ⟨prog, ⟨?_, ?_, ⟨span, gap, ?_⟩, read, reader, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [dst]
    exact liveExit h.image h.frame ctx.status (fun nz => (h.status nz).mono h.subset)
  · rw [dst]
    exact h.copy.after path (keep _ _ ctx.away)
  · rw [dst]
    exact unlock.script.1.storeField 1984 24 (by decide)
  · rw [pushDelete]
    exact ⟨h.release.2.2.mono h.subset, Eval.preserve path h.release.1 h.release.2.1,
      h.release.2.1⟩
  · rw [dst]
    exact main.empty
  · rw [dst, output]
    refine ⟨?_, ?_, fun nz => (ctx.status nz).2.field 1984 24 (by decide)⟩
    all_goals
      rw [BitVec.add_assoc]
      apply DisjointRead.atOffsets
      decide
  · rw [bits, off]
  rw [← pc, ← tls]

/-- The checked unlocking call exposes the original program and
empty stack to the reader and the insertion helper. -/
theorem Zero.unlockInputs
    (h : Zero p live remaining s.mem bias sp low fs canary r)
    (ctx : Context p s.mem bias sp fs (r 9) canary) (off : r 1 = 0)
    (unlock : Locking p s.mem (bias + coreAMD64EvalScriptBase) sp (r 9) fs (r 7) data stop bytes)
    (span : Span live data bytes.length) (gap : DisjointRead low 136 data bytes.length)
    (read : UserSpan p.readable data bytes.length)
    (reader : Span live (bias + coreAMD64EvalScriptBase + 0xd3b0)
      TokenizerImages.coreAMD64GetOp.size)
    (path : CheckedTrace p s t)
    (start : UnlockingCall (bias + coreAMD64VerifyScriptBase) sp fs canary r s.mem t) :
    Eval.Program p t.mem (bias + coreAMD64EvalScriptBase) sp fs (r 9) canary
      (bias + coreAMD64VerifyScriptBase + 324) t.regs data stop bytes ∧
    Eval.Payload.Inputs p live t.mem t.regs (bias + coreAMD64EvalScriptBase) sp low fs
      (r 9) canary data bytes.length ∧
    Output.Header t.mem (t.regs 7) 0 0 0 ∧ Eval.Outside (r 9) (t.regs 9) (t.regs 7) 24 ∧
    (t.regs 2).truncate 32 &&& 64 = 0 ∧
    (⟨bias + coreAMD64EvalScriptBase, t.regs, t.flags, t.mem, fs⟩ : State) = t :=
  h.unlockAdmitted ctx (by rw [off]; rfl) unlock span gap read reader path start

end BtcLean.Impl.ISA.X86.Verify
