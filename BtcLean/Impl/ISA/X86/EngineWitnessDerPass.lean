import BtcLean.Impl.ISA.X86.EngineWitnessDerBranch

/-!
  # The x86-64 checked nil return under DERSIG

  Checked claims:
  * The DER decision leaves both saved frame words intact.
  * A successful encoding test returns nil through the actual
    parser link and retains the selected method's stack slot.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory Word readLE DisjointRead)
open Spend SpendImages Tokenizer
open RV64.EngineWitness (live old window separate outside)
open RV64.NewEngine (Loaded)
open X86.NewEngine X86.Execute
open KeyHash

set_option maxRecDepth 65536

variable {i : Nat} {signature key : Script.Token} {method : UInt8}
  {m : Memory} {a s t u v z : State} {flags : Script.Flags}

/-- The checker retains its caller's saved base pointer at the selected branch. -/
theorem DerBranch.base
    (run : DerBranch m flags i signature method t u v z) :
    readLE z.mem (valueFrame + 40) 8 = u.regs 5 := by
  obtain ⟨_, _, _, _, _, _, _, _, same⟩ := run.result
  simp (disch := decide) only [same, run.length.spills, encodingWrites,
    DisjointRead.read_field, Scan.read_eight]

/-- On a valid body, the linked nil return starts at the final branch of
this exact DERSIG trace and restores the parser's frame. -/
theorem DerBranch.pass (run : DerBranch m flags i signature method t u v z)
    (entry : EncodingRequest m flags i signature key t u method)
    (ok : DerFailure.classify signature.data = none) :
    ∃ y, Returns permissions z (· = y) ∧ EncodingReturned permissions valueFrame u y := by
  obtain ⟨pc, top, _, g, fs, lo, hi, wordAt, mem⟩ := run.result
  rw [ok] at pc
  change z.pc = btcdAMD64CheckSignatureEncodingBase + 452 at pc
  have fn := run.length.code
  rw [← mem] at fn
  have done := derReturn (r := z.regs) (f := z.flags) (fs := z.fsBase) fn.1 fn.2.1
    (by rw [wordAt, run.length.flagsWord]; exact (btcdFlagArgument_lowS flags).2)
    (readable (by decide)) (top.trans run.length.stack.1)
    (by rw [mem, run.length.link]; decide)
  rw [← pc] at done
  obtain ⟨pre, y, trace, ret, step, addr, rsp, bp, goroutine, tls, l, h, heap, ax, bx⟩ := done
  obtain ⟨thread, base, b, c⟩ := run.length.thread
  refine ⟨y, ⟨pre, y, trace, ret, step, rfl⟩,
    ⟨pre, y, run.length.trace.trans (run.trace.trans trace), ret, step, rfl⟩,
    ?_, rsp, bp.trans run.base, ?_, tls.trans (fs.trans base), l.trans (lo.trans b),
    h.trans (hi.trans c), ax, bx, heap.trans (mem.trans run.length.spills)⟩
  · rw [addr, mem, run.length.link, entry.link]
  exact goroutine.trans (g.trans (thread.trans entry.state.g.symm))

end BtcLean.Impl.ISA.X86.EngineWitness.WithWitness
