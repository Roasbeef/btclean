import BtcLean.Impl.ISA.RV64.EngineWitnessStripResult
import BtcLean.Impl.ISA.RV64.ExecuteSigningCopy

/-!
  # Calling the RV64 transaction copy with the original source

  Checked claims:
  * The three saved slice fields do not disturb the transaction word.
  * At the call, the first argument is the original engine transaction.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {i pos : Nat} {sig h bytes code : List UInt8} {signature key : Script.Token}
  {body : TxBody} {input : TxIn} {method : UInt8} {m heap : Memory}
  {j s t u v a b c : State} {ptr : Word}

/-- The copied message is the one selected by the original execution. -/
structure CloneCall (t c : State) : Prop where
  /-- The entire call path is checked under the initial permissions. -/
  trace : CheckedTrace permissions t c
  /-- The target is the linked routine. -/
  pc : c.pc = btcdRV64ShallowCopyTxBase
  /-- The call returns to the next signing instruction. -/
  link : c.regs 1 = btcdRV64CalcSignatureHashBase + 136
  /-- The signing frame and goroutine reach the callee. -/
  caller : c.regs 2 = signingSP ∧ c.regs 27 = 0x6000
  /-- The first argument is the engine's own message. -/
  arg : c.regs 10 = window 0 + 8
  /-- The callee sees the exact three spills. -/
  mem : c.mem = signingScript t.mem signingSP t.regs

/-- The three script words stay within the caller's local area. -/
theorem CloneCall.frame (call : CloneCall t c) : Framed t.mem c.mem signingSP 144 := by
  rw [call.mem]
  exact signingScript_frame

/-- The complete sequence of calls keeps all original live data. -/
theorem CloneCall.kept (call : CloneCall t c) (exit : StripReturned ptr code v t)
    (cut : SigningCut u v 116) : Core.Heap.Preserved live old 296 u.mem c.mem :=
  (cut.kept.trans exit.frame.kept).trans
    (fun _ _ held gap => call.frame _ _ (outside (by decide) (by decide) held gap))

/-- The checked +124 continuation supplies the original transaction
regardless of the number of completed token calls. -/
theorem StripReturned.clone (exit : StripReturned ptr code v t) (cut : SigningCut u v 116)
    (entry : LegacyHashAt m body i h bytes method j s u) : ∃ c, CloneCall t c := by
  have image := entry.code.after (cut.kept.trans exit.frame.kept)
  obtain ⟨c, trace, pc, link, sp, g, mem, tx⟩ :=
    signingCopy (r := t.regs) image.1 image.2.1
      (separate (by decide) (by decide +kernel) (by decide +kernel))
      (writable (by decide) (by decide)) (readable (by decide)) (by decide) exit.caller.1
  rw [← exit.pc] at trace
  refine ⟨c, trace, pc, link, ⟨sp, g.trans exit.caller.2⟩, ?_, mem⟩
  rw [tx, exit.frame.1 _ _ (separate (by decide) (by decide) (by decide)), cut.mem, signingSaved]
  simp (disch := decide) only [DisjointRead.read_field, Scan.read_eight, entry.args.2.1]

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
