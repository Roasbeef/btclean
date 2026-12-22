import BtcLean.Impl.ISA.RV64.EngineWitnessParsePath

/-!
  # The RV64 parser with selected replies

  The key parser may terminate the parse immediately. Otherwise the
  next reply belongs to the original signature without the method.

  Checked claims:
  * The selected replies reach the matching parser exit.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory State Word readLE)
open Spend SpendImages Tokenizer
open RV64.NewEngine RV64.Execute
open KeyHash
open BtcLean.Script
open TokenizerImages
set_option maxRecDepth 65536

variable {i : Nat} {signature : Script.Token} {method : UInt8} {flags : Script.Flags}
  {m : Memory} {a b j s t u v : State} {sig hash : List UInt8} {input : TxIn} {tx : Tx}

/-- Both parser calls retain their real argument bytes. Only a
successful key parse leads to the signature parser. -/
def ParserSelected (sample : Memory) (bits : Word) (t out : State) (method : UInt8)
    (signature key : Script.Token) (last : State) : Prop :=
  ParseRequest out btcdRV64ECDSAPubKeyParsesBase btcdRV64ECDSAPubKeyParses
    (btcdRV64ParseBaseSigAndPubkeyBase + 252) key.data ∧
  ∃ u w,
    ParseAnswer sample out u (keyParses key.data) ∧
    u.pc = btcdRV64ParseBaseSigAndPubkeyBase + 252 ∧
    CheckedTrace permissions u w ∧ EncodingState t w method bits ∧
    if keyParses key.data then
      w.regs 10 = t.regs 13 ∧ w.regs 11 = t.regs 14 + -1 ∧ w.regs 12 = t.regs 15 ∧
      ParseRequest w btcdRV64ECDSASignatureParsesBase btcdRV64ECDSASignatureParses
        (btcdRV64ParseBaseSigAndPubkeyBase + 270) signature.data.dropLast ∧
      ParseAnswer sample w last (signatureParses signature.data.dropLast)
    else w.pc = btcdRV64ParseBaseSigAndPubkeyBase + 320 ∧ w.mem = u.mem ∧ last = w

/-- The chosen parser replies reach the continuation on either
the public key failure or the subsequent signature result. -/
theorem selectParser (sample : Memory) {bits : Word} {out : State}
    {key : Token} {post : State → Prop}
    (run : ParsedWith bits t out method signature key post) :
    ∃ last, ParserSelected sample bits t out method signature key last ∧ post last := by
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

end BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness
