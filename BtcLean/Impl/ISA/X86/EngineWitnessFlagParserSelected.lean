import BtcLean.Impl.ISA.X86.EngineWitnessParsePath

/-!
  # The x86-64 parser with selected replies

  The key parser may terminate the parse immediately. Otherwise the
  next reply belongs to the original signature without the method.

  Checked claims:
  * The selected replies reach the matching parser exit.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory Word readLE)
open Spend SpendImages Tokenizer
open RV64.EngineWitness (Segment live old window separate outside interval)
open X86.NewEngine X86.Execute
open KeyHash
open BtcLean.Script
open TokenizerImages
set_option maxRecDepth 65536

variable {i : Nat} {signature : Script.Token} {method : UInt8} {flags : Script.Flags}
  {m : Memory} {a b j s t u v : State} {sig hash : List UInt8} {input : TxIn} {tx : Tx}

/-- Both parser calls retain their real argument bytes. Only a
successful key parse leads to the signature parser. -/
def ParserSelected (sample : Memory) (out result : State) (method : UInt8)
    (signature key : Script.Token) (last : State) : Prop :=
  ParseRequest result btcdAMD64ECDSAPubKeyParsesBase btcdAMD64ECDSAPubKeyParses
    (btcdAMD64ParseBaseSigAndPubkeyBase + 331) key.data ∧
  ∃ u w,
    ParseAnswer sample result u (keyParses key.data) ∧
    u.pc = btcdAMD64ParseBaseSigAndPubkeyBase + 331 ∧
    CheckedTrace permissions u w ∧ ParseHeld out w method ∧
    if keyParses key.data then
      w.regs 0 = out.regs 7 ∧ w.regs 3 = out.regs 6 + (-1) ∧ w.regs 1 = out.regs 8 ∧
      ParseRequest w btcdAMD64ECDSASignatureParsesBase btcdAMD64ECDSASignatureParses
        (btcdAMD64ParseBaseSigAndPubkeyBase + 358) signature.data.dropLast ∧
      ParseAnswer sample w last (signatureParses signature.data.dropLast)
    else w.pc = btcdAMD64ParseBaseSigAndPubkeyBase + 398 ∧ w.mem = u.mem ∧ last = w

/-- The chosen parser replies reach the continuation on either
the public key failure or the subsequent signature result. -/
theorem selectParser (sample : Memory) {out result : State}
    {key : Token} {post : State → Prop}
    (run : Parsed out result method signature key post) :
    ∃ last, ParserSelected sample out result method signature key last ∧ post last := by
  obtain ⟨request, answers⟩ := run
  obtain ⟨u, w, keyAnswer, link, trace, held, branch⟩ := answers sample
  by_cases ok : keyParses key.data = true
  · rw [ite_eq_left ok] at branch
    obtain ⟨ptr, size, cap, ask, sigAnswers⟩ := branch
    obtain ⟨last, resultAt, rest⟩ := sigAnswers sample
    refine ⟨last, ⟨request, u, w, keyAnswer, link, trace, held, ?_⟩, rest⟩
    rw [ite_eq_left ok]
    exact ⟨ptr, size, cap, ask, resultAt⟩
  rw [ite_eq_right ok] at branch
  obtain ⟨pc, kept, rest⟩ := branch
  refine ⟨w, ⟨request, u, w, keyAnswer, link, trace, held, ?_⟩, rest⟩
  rw [ite_eq_right ok]
  exact ⟨pc, kept, rfl⟩

end BtcLean.Impl.ISA.X86.EngineWitness.WithWitness
