import BtcLean.Impl.ISA.RV64.EngineWitnessStripAt
import BtcLean.Impl.ISA.RV64.NextSuccessAccess
import BtcLean.Impl.ISA.Outcome

/-!
  # The RV64 separator loop satisfies the tokenizer ABI

  Checked claims:
  * The local receiver admits entry and both stack stores.
  * At each nonterminal position the actual script pointer, table
    and width record meet the checked payload reader's conditions.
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

/-- The measured stack and local receiver are accessible and aligned. -/
theorem StripAt.entry (call : StripAt ptr code pos s) : Next.EntryAccess permissions s.regs := by
  obtain ⟨sp, g⟩ := call.caller
  constructor
  · exact call.view.tokenizer.2.1
  · rw [g]
    exact ⟨by decide, readable (by decide)⟩
  · rw [sp]
    exact ⟨by decide, writable (by decide) (by decide)⟩
  · rw [sp]
    exact ⟨by decide, readable (by decide)⟩
  · rw [call.receiver]
    exact readable (by decide)
  rw [call.receiver]
  decide

/-- The successful Next theorem applies at every unconsumed opcode
of either script, including the direct 20-byte push. -/
theorem StripAt.access (call : StripAt ptr code pos s) (lt : pos < code.length) :
    Next.PushAccess permissions s.regs s.mem ptr code pos 25 lt := by
  obtain ⟨sp, g⟩ := call.caller
  have bound := call.view.size.2
  have table := Sequence.lookup (bound.trans (by decide)) code[pos]
  have clear := call.view.apart
  have protectedText : Apart (Next.frame stripSP) btcdRV64NextBase btcdRV64Next.size :=
    separate (by decide) (by decide +kernel) (by decide +kernel)
  refine ⟨bound.trans_lt (by decide), bound, by decide, call.entry,
    ⟨table.1, table.2.1, call.view.read, table.2.2.2⟩, ?_, ?_,
    ⟨by decide, readable (by decide)⟩, call.view.tokenizer.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    by rw [sp]; exact protectedText, ?_⟩
  · rw [call.receiver]
    exact writable (by decide) (by decide)
  · rw [sp]
    exact ⟨by decide, writable (by decide) (by decide)⟩
  · rw [g, call.view.guard, sp]
    decide
  · rw [call.link]
    decide
  · rw [call.receiver]
    exact call.input
  · rw [sp, call.receiver]
    exact ⟨separate (by decide) (by decide) (by decide), clear.field 0 8 (by decide),
      separate (by decide) (by decide) (by decide)⟩
  · rw [sp, call.receiver]
    exact ⟨separate (by decide) (by decide) (by decide), clear.field 112 8 (by decide),
      separate (by decide) (by decide) (by decide)⟩
  · rw [call.receiver]
    exact clear.field 192 88 (by decide)
  · rw [call.receiver]
    exact separate (by decide) (by decide) (by decide)
  rw [call.receiver]
  exact separate (by decide) (by decide +kernel) (by decide +kernel)

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
