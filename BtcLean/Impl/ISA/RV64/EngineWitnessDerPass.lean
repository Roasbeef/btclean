import BtcLean.Impl.ISA.RV64.EngineWitnessDerBranch

/-!
  # The RV64 checked nil return under DERSIG

  Checked claims:
  * The reached signature frame suffices for either public key length.
  * The DER decision leaves both saved frame words intact.
  * A successful encoding test returns nil through the actual
    parser link and retains the selected method's stack slot.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory State Word readLE DisjointRead)
open Spend SpendImages Tokenizer
open RV64.NewEngine RV64.Execute
open KeyHash

set_option maxRecDepth 65536

variable {i : Nat} {signature key : Script.Token} {method : UInt8}
  {m : Memory} {a s t u v z : State} {flags : Script.Flags}

/-- The checker retains its caller's saved return link at the selected branch. -/
theorem DerBranch.link
    (run : DerBranch m flags i signature method t u v z) :
    readLE z.mem policySP 8 = u.regs 1 := by
  obtain ⟨_, _, _, _, same⟩ := run.result
  rw [same, run.length.spills, policySpills]
  conv_lhs => arg 2; rw [← add_zero policySP]
  simp (disch := decide) only [DisjointRead.read_field, Scan.read_eight]

/-- A prefix that passes DER checking reaches the nil return
through the saved parser frame regardless of the key length. -/
theorem DerBranch.passWithFrame (run : DerBranch m flags i signature method t u v z)
    (entry : SignatureEncodingFrame m flags i signature t u method)
    (parser : SignatureParserFrame m flags i signature s t)
    (ok : DerFailure.classify signature.data = none) :
    ∃ y, Returns permissions z (· = y) ∧ CheckedPolicy u y := by
  obtain ⟨pc, top, thread, wordAt, mem⟩ := run.result
  rw [ok] at pc
  change z.pc = btcdRV64CheckSignatureEncodingBase + 374 at pc
  have fn := run.length.code
  rw [← mem] at fn
  have done := derReturn (r := z.regs) fn.1 fn.2.1
    (by rw [wordAt, run.length.flagsWord]; exact (btcdFlagArgument_lowS flags).1)
    (top.trans run.length.stack.1) run.link (by rw [entry.call.link]; decide)
    ⟨by decide, readable (by decide)⟩
  rw [← pc] at done
  obtain ⟨pre, y, trace, ret, step, result⟩ := done
  have same : z.regs 27 = u.regs 27 := thread.trans (run.length.stack.2.trans
    (entry.call.thread.trans parser.path.regs.2).symm)
  rw [same, mem, run.length.spills] at result
  exact ⟨y, ⟨pre, y, trace, ret, step, rfl⟩,
    ⟨pre, y, run.length.trace.trans (run.trace.trans trace), ret, step, rfl⟩, result⟩

/-- On a valid body, the linked nil return starts at the final branch of
this exact DERSIG trace and restores the parser's frame. -/
theorem DerBranch.pass (run : DerBranch m flags i signature method t u v z)
    (entry : EncodingRequest m flags i signature key t u method)
    (parser : ParserCall m flags i signature key s t)
    (ok : DerFailure.classify signature.data = none) :
    ∃ y, Returns permissions z (· = y) ∧ CheckedPolicy u y :=
  run.passWithFrame entry.signatureFrame parser.signatureFrame ok

end BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness
