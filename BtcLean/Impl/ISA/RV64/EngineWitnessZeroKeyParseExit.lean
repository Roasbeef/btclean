import BtcLean.Impl.ISA.RV64.EngineWitnessZeroKeyParseCall
import BtcLean.Impl.ISA.RV64.EngineWitnessZeroKeyParseReply
import BtcLean.Impl.ISA.RV64.EngineWitnessFlagAnswers

/-!
  # The checked RV64 branch after parsing an empty key

  The public key parser returns to the original call site. Its
  computed false result selects the key failure path directly.

  Checked claims:
  * Every reply reaches the key failure block without a signature
    parser call. It preserves the engine and live caller memory.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory State)
open Spend SpendImages Tokenizer
open RV64.NewEngine RV64.Execute
open KeyHash

set_option maxRecDepth 65536

variable {i : Nat} {signature : Script.Token} {op : UInt8} {method : UInt8} {sig : List UInt8}
  {m : Memory} {s t u v : State} {flags : Script.Flags}

/-- The reply and the resulting failure block share one checked path,
including all reads needed by the caller's return. -/
structure EmptyKeyParserExit (m : Memory) (flags : Script.Flags) (i : Nat)
    (signature : Script.Token) (op method : UInt8) (t v : State)
    (scratch : Memory) (back out : State) : Prop where
  /-- The actual key parser request determines the response. -/
  reply : EmptyKeyParseAnswer scratch v back
  /-- The primitive resumes at the original linked call site. -/
  link : back.pc = btcdRV64ParseBaseSigAndPubkeyBase + 252
  /-- The caller follows the checked key failure branch. -/
  trace : CheckedTrace permissions back out
  /-- No signature parser is needed to reach the key failure block. -/
  pc : out.pc = btcdRV64ParseBaseSigAndPubkeyBase + 320
  /-- The branch itself does not change memory. -/
  unchanged : out.mem = back.mem
  /-- The reached parser exit retains the selected argument and constructor fields. -/
  result : AnswerState m flags i signature ⟨op, []⟩ method t out

/-- Every permitted key service reply reaches the original parser's
key failure block with the live caller and method byte preserved. -/
theorem KeyParserCall.answerZeroKey
    (call : KeyParserCall m flags i signature ⟨op, []⟩ method t u v)
    (entry : SignatureEncodingFrame m flags i signature t u method)
    (parser : EmptyKeyParserCall m flags i sig signature op s t) (scratch : Memory) :
    ∃ back out, EmptyKeyParserExit m flags i signature op method t v scratch back out := by
  have area := KeyParserEntry.frameWith call.path entry.call
  obtain ⟨back, reply⟩ := zeroKeyParseAnswer call.request.pc call.request.ret
    call.request.stack call.request.length scratch
  have pc := reply.pc.trans call.path.link
  have held := call.path.held.emptyAnswer reply
  have code := (parser.code 5 rfl).after held.kept
  obtain ⟨out, run, top, thread, mem, branch⟩ :=
    branchKey (r := back.regs) code.1 code.2.1 held.stack (keyParses []) reply.result
      (readable (by decide)) (by decide)
  rw [← pc] at run
  rw [emptyKeyParses] at branch
  have atError : out.pc = btcdRV64ParseBaseSigAndPubkeyBase + 320 := branch
  have st := held.afterWith top thread (by rw [mem]; exact ⟨fun _ _ _ => rfl, rfl⟩)
  have frame : ParseFrame t out := by
    unfold ParseFrame
    rw [mem]
    intro x n gap
    have lower : Btcd.RiscV.DisjointRead 0x7000 (parseScratch + 16) x n :=
      fun j hj => Nat.le_trans (by decide) (gap j hj)
    exact (reply.frame _ _ lower).trans (area _ _ gap)
  refine ⟨back, out, reply, pc, run, atError, mem, ⟨st, frame, ?_⟩, ?_, parser.kept.trans st.kept⟩
  · simpa only [emptyKeyParses, Bool.false_eq_true, ite_false] using atError
  apply parser.fields.after
  intro addr width read
  exact frame _ _ (read.apart (separate (by decide) (by decide) (by decide))
    (separate (by decide) (by decide) (by decide)))

end BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness
