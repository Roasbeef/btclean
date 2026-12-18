import SailExecuteKeyParseSelected
import SailExecuteKeyParseReturn

/-!
  # Both linked encoding returns before public-key parsing

  The two helpers check the original clear flag word. Each
  paired return feeds the next parser segment, with the same
  saved key and original engine.

  Checked claims:
  * The original key reaches the linked public-key parser after
    two measured nil returns under clear flags.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open PushFixture (ram ordinary below)
open Execute (policyNext policyParse)
open EngineWitness.KeyHash (EncodingEntry EncodingPath PolicyFrame)

set_option maxRecDepth 65536

variable {m : Memory} {body : TxBody} {i : Nat} {sig h : List UInt8}
  {signature key : Script.Token} {a s t u : State}

/-- The two nil encoding returns reach distinct links in the
value parser before the actual public-key parsing call. -/
def PolicySteps (t u out : State) : Prop :=
  ∃ v w y, PairedReturn ram btcdRV64CheckSignatureEncodingBase
      btcdRV64CheckSignatureEncoding u (· = v) ∧
    v.pc = btcdRV64ParseBaseSigAndPubkeyBase + 222 ∧ v.regs 10 = 0 ∧
    ValueSteps v w ∧ w.pc = btcdRV64CheckPubKeyEncodingBase ∧
    w.regs 10 = t.regs 16 ∧ w.regs 11 = t.regs 10 ∧ w.regs 12 = t.regs 11 ∧
    w.regs 13 = t.regs 12 ∧
    PairedReturn ram btcdRV64CheckPubKeyEncodingBase
      btcdRV64CheckPubKeyEncoding w (· = y) ∧
    y.pc = btcdRV64ParseBaseSigAndPubkeyBase + 238 ∧ y.regs 10 = 0 ∧
    ValueSteps y out

/-- The two actual encoding returns and the following parser call
retire in Sail with the original slots and caller links. -/
theorem policySteps {method : UInt8}
    (entry : EncodingEntry m body i sig h signature key a s t u method) :
    ∃ out, EncodingPath t u out method ∧ PolicySteps t u out := by
  obtain ⟨v, sigCheck, first, sigReturn⟩ :=
    checkHelper entry.state (.inl ⟨rfl, rfl⟩) entry.call.pc
    entry.loaded entry.receiver.1 (by rw [entry.call.link]; decide)
  have base := entry.parser.code (base := btcdRV64ParseBaseSigAndPubkeyBase)
    (bytes := btcdRV64ParseBaseSigAndPubkey) 5 rfl
  have back := sigCheck.2.1.trans entry.call.link
  have code := base.after first.kept
  obtain ⟨_, _, keyPtr, keyLen, keyCap, _, _, _, vm, _⟩ := first.saved
  obtain ⟨w, start, pc, top, thread, link, heap, engine, ptr, len, cap⟩ :=
    policyNext (p := parseValuesText) (r := v.regs) code.1 (restricted code.2.1)
      first.stack sigCheck.2.2.2.2.2.1
      vm keyPtr keyLen keyCap (below (by decide)) (by decide)
  rw [← back] at start
  have ready := first.after top thread (by rw [heap]; exact ⟨fun _ _ _ => rfl, rfl⟩)
  have check := entry.parser.code (base := btcdRV64CheckPubKeyEncodingBase)
    (bytes := btcdRV64CheckPubKeyEncoding) 2 rfl
  obtain ⟨y, keyCheck, second, keyReturn⟩ := checkHelper ready (.inr ⟨rfl, rfl⟩) pc
    (check.after ready.kept)
    (engine.trans entry.parser.engine) (by rw [link]; decide)
  have resume := keyCheck.2.1.trans link
  have finalCode := base.after second.kept
  obtain ⟨_, _, input, size, capacity, _⟩ := second.saved
  obtain ⟨out, finish, addr, rsp, g, ret, mem, x, n, z⟩ :=
    policyParse (p := parseValuesText) (r := y.regs) finalCode.1 (restricted finalCode.2.1)
      second.stack keyCheck.2.2.2.2.2.1
      input size capacity (below (by decide)) (by decide)
  rw [← resume] at finish
  have firstPart := oneSegment parseValuesFetches ordinary code.2.1 code.1 start
    (by rw [pc]; decide)
  have lastPart := oneSegment parseValuesFetches ordinary finalCode.2.1 finalCode.1 finish
    (by rw [addr]; decide)
  refine ⟨out, ⟨⟨v, w, y, sigCheck, back, start.mono (textAllowed _ _), pc, engine,
    ptr, len, cap, keyCheck, resume, finish.mono (textAllowed _ _)⟩,
    addr, ret, second.after rsp g (by
      rw [mem]; exact ⟨fun _ _ _ => rfl, rfl⟩), ⟨x, n, z⟩, ?_⟩,
    v, w, y, sigReturn, back, sigCheck.2.2.2.2.2.1, firstPart, pc, engine, ptr, len,
    cap, keyReturn, resume, keyCheck.2.2.2.2.2.1, lastPart⟩
  rw [mem]
  exact PolicyFrame.trans (by rw [heap]; exact sigCheck.frame) keyCheck.frame

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.policySteps

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
