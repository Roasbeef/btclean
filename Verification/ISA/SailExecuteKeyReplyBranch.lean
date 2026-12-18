import SailExecuteKeyParseThrough
import BtcLean.Impl.ISA.RV64.EngineWitnessVerifierParsed

/-!
  # The paired branch on the live key parse result

  The supplied parser service answers on the measured SEC1
  slice. The linked client tests that answer and reloads the
  signature only for a parsed key.

  Checked claims:
  * Each key service scratch gives the actual failure block or
    the linked signature request with its shortened prefix.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open EngineWitness (permissions)
open PushFixture (ordinary below)
open Execute (branchKey)
open EngineWitness.KeyHash (EncodingState ParseRequest ParseAnswer ParseFrame parseAnswer)
open Spend (keyParses)

set_option maxRecDepth 65536

variable {tx : Tx} {input : TxIn} {i : Nat} {h : List UInt8} {signature key : Script.Token}
  {a s t u out : State} {method : UInt8}

/-- The measured branch after a key reply either reloads the
actual shortened signature slice or reaches the key failure block. -/
def KeyBranch (t out : State) (method : UInt8) (signature key : Script.Token)
    (scratch : Memory) (v w : State) : Prop :=
  ParseAnswer scratch out v (keyParses key.data) ∧
  v.pc = btcdRV64ParseBaseSigAndPubkeyBase + 252 ∧
  CheckedTrace permissions v w ∧ ValueSteps v w ∧ EncodingState t w method ∧
  ParseFrame t w ∧
  if keyParses key.data then
    w.regs 10 = t.regs 13 ∧ w.regs 11 = t.regs 14 + -1 ∧ w.regs 12 = t.regs 15 ∧
    ParseRequest w btcdRV64ECDSASignatureParsesBase btcdRV64ECDSASignatureParses
      (btcdRV64ParseBaseSigAndPubkeyBase + 270) signature.data.dropLast
  else w.pc = btcdRV64ParseBaseSigAndPubkeyBase + 320 ∧ w.mem = v.mem

/-- The original caller slots supply both the shortened length and
the exact signature bytes if the key parses. Otherwise the actual
zero result reaches the checked failure branch. -/
theorem ParsePath.branch (path : ParsePath tx i input h signature key a s t u out method)
    (scratch : Memory) : ∃ v w, KeyBranch t out method signature key scratch v w := by
  have entry := path.entry
  obtain ⟨v, reply⟩ := parseAnswer entry.path.held.stack (entry.answer scratch)
  have pc := reply.pc.trans entry.path.link
  have held := entry.path.held.answer reply
  have code := (entry.encoding.parser.code (base := btcdRV64ParseBaseSigAndPubkeyBase)
    (bytes := btcdRV64ParseBaseSigAndPubkey) 5 rfl).after held.kept
  obtain ⟨w, run, top, thread, mem, branch⟩ :=
    branchKey (p := parseValuesText) (r := v.regs) code.1 (restricted code.2.1)
      held.stack (keyParses key.data) reply.result (below (by decide)) (by decide)
  rw [← pc] at run
  have st := held.after top thread (by rw [mem]; exact ⟨fun _ _ _ => rfl, rfl⟩)
  have frame : ParseFrame t w := by
    unfold ParseFrame
    rw [mem]
    exact entry.frame.after reply
  have paired := oneSegment parseValuesFetches ordinary code.2.1 code.1 run
  refine ⟨v, w, reply, pc, run.mono (textAllowed _ _), paired ?_, st, frame, ?_⟩
  · split at branch
    · rw [branch.1]
      decide
    rw [branch]
    decide
  split at branch <;> rename_i ok
  · rw [ite_eq_left ok]
    obtain ⟨target, link, ptr, len, cap⟩ := branch
    obtain ⟨_, _, _, _, _, x, n, z, _⟩ := held.saved
    exact ⟨ptr.trans x, len.trans n, cap.trans z,
      st.request entry.encoding.parser target link (ptr.trans x) (len.trans n)⟩
  rw [ite_eq_right ok]
  exact ⟨branch, mem⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.ParsePath.branch

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
