import BtcLean.Impl.ISA.X86.EngineWitnessFlagAnswers
import BtcLean.Impl.ISA.X86.EngineWitnessZeroKeyParseDer
import BtcLean.Impl.ISA.X86.EngineWitnessZeroKeyParseReply

/-!
  # The linked x86-64 test after an empty-key parse

  A rejected key returns to the parser's byte test. Its measured branch
  targets the error return without calling the signature primitive.

  Checked claims:
  * The key request, zero-byte reply and branch share the original caller.
  * The parser reaches the existing error continuation with the original
    engine fields and protected memory for every scratch choice.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory)
open Spend SpendImages Tokenizer
open RV64.EngineWitness (live old separate)
open X86.NewEngine X86.Execute
open KeyHash

set_option maxRecDepth 65536

variable {i : Nat} {signature : Script.Token} {method op : UInt8} {sig : List UInt8}
  {m : Memory} {s t u v : State} {flags : Script.Flags}

/-- The zero-length request and its reply lead to the linked error
branch, preserving the active caller while taking no signature call. -/
structure EmptyKeyParserExit (m : Memory) (flags : Script.Flags) (i : Nat)
    (signature : Script.Token) (op method : UInt8) (t v : State)
    (scratch : Memory) (back w : State) : Prop where
  /-- The request supplies the exact parser image, return slot and zero-byte key. -/
  request : ParseRequest v btcdAMD64ECDSAPubKeyParsesBase btcdAMD64ECDSAPubKeyParses
    (btcdAMD64ParseBaseSigAndPubkeyBase + 331) []
  /-- The service returns from that same request. -/
  answer : EmptyKeyParseAnswer scratch v back
  /-- The caller resumes at its linked return address. -/
  link : back.pc = btcdAMD64ParseBaseSigAndPubkeyBase + 331
  /-- The observed result byte controls the fetched instructions. -/
  path : CheckedTrace permissions back w
  /-- The branch selects the key parse error. -/
  target : w.pc = btcdAMD64ParseBaseSigAndPubkeyBase + 398
  /-- No signature call updates the stack along this branch. -/
  same : w.mem = back.mem
  /-- The existing exit state retains the caller and method byte. -/
  result : AnswerState m flags i signature ⟨op, []⟩ method t w

/-- Every permitted scratch choice returns zero to the measured key
test, which takes the error branch without consulting a signature parser. -/
theorem KeyParserCall.answerZeroKey
    (call : KeyParserCall m flags i signature ⟨op, []⟩ method t u v)
    (parser : EmptyKeyParserCall m flags i sig signature op s t)
    (scratch : Memory) :
    ∃ back w, EmptyKeyParserExit m flags i signature op method t v scratch back w := by
  obtain ⟨back, answer⟩ := zeroKeyParseAnswer call.request scratch
  have held := call.path.held.parse.emptyAnswer answer
  have code := (parser.code (base := btcdAMD64ParseBaseSigAndPubkeyBase)
    (bytes := btcdAMD64ParseBaseSigAndPubkey) 3 rfl).after held.kept
  have pc := answer.pc.trans call.request.2.2.2.1
  obtain ⟨_, w, run, bp, g, tls, lo, hi, branch⟩ :=
    branchKey back code.1 code.2.1 (readable (by decide)) (writable (by decide) (by decide))
      pc answer.stack false answer.result
  obtain ⟨target, top, mem⟩ := branch
  have st := held.after (u := w) bp g tls lo hi (by rw [mem]; exact fun _ _ _ => rfl)
  refine ⟨back, w, call.request, answer, pc, run, target, mem,
    ⟨st, top, ?_⟩, ?_, parser.kept.trans st.kept⟩
  · rw [ite_eq_right (show ¬keyParses [] = true by rw [emptyKeyParses]; decide)]
    exact target
  apply parser.fields.after
  intro addr width read
  exact st.frame _ _ (read.apart (separate (by decide) (by decide) (by decide))
    (separate (by decide) (by decide) (by decide)))

end BtcLean.Impl.ISA.X86.EngineWitness.WithWitness
