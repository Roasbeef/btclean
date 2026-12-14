import BtcLean.Impl.ISA.RV64.EngineWitnessPolicyState

/-!
  # The actual RV64 path to ECDSAPubKeyParses

  Checked claims:
  * The two checked nil returns lead to the key parser's call.
  * The slice passed to that call is the original public key.
  * The caller's own links and selected transaction remain available.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {i : Nat} {sig h : List UInt8} {signature key : Script.Token}
  {body : TxBody} {input : TxIn} {method : UInt8}
  {m heap : Memory} {a s t u v w out : State}

/-- The parser returns from both checked methods through their actual
links, then calls the cryptographic key parser with the same three words. -/
structure EncodingPath (t u out : State) (method : UInt8) : Prop where
  /-- The two nil returns on this path are separated by the linked key check. -/
  path : ∃ v w y, CheckedPolicy u v ∧
    v.pc = btcdRV64ParseBaseSigAndPubkeyBase + 222 ∧ CheckedTrace permissions v w ∧
    w.pc = btcdRV64CheckPubKeyEncodingBase ∧ w.regs 10 = t.regs 16 ∧
    w.regs 11 = t.regs 10 ∧ w.regs 12 = t.regs 11 ∧ w.regs 13 = t.regs 12 ∧
    CheckedPolicy w y ∧ y.pc = btcdRV64ParseBaseSigAndPubkeyBase + 238 ∧
    CheckedTrace permissions y out
  /-- The next instruction is the entry of the public-key parser. -/
  pc : out.pc = btcdRV64ECDSAPubKeyParsesBase
  /-- Its link leads to the test of the parsing result. -/
  link : out.regs 1 = btcdRV64ParseBaseSigAndPubkeyBase + 252
  /-- The key, signature, guard and hash type are still available to the caller. -/
  held : EncodingState t out method
  /-- The original key pointer, length and capacity are the three arguments. -/
  args : out.regs 10 = t.regs 10 ∧ out.regs 11 = t.regs 11 ∧ out.regs 12 = t.regs 12
  /-- Both checked helpers preserve the caller's live reads. -/
  frame : PolicyFrame u.mem out.mem

/-- The actual nil results select both continuation sites in turn and
the parser reloads the complete key from the original input. -/
theorem EncodingEntry.parseKey
    (entry : EncodingEntry m body i sig h signature key a s t u method) :
    ∃ out, EncodingPath t u out method := by
  obtain ⟨v, sigCheck, first⟩ := entry.state.check (.inl ⟨rfl, rfl⟩) entry.call.pc
    entry.loaded entry.receiver.1 (by rw [entry.call.link]; decide)
  have base := entry.parser.code (base := btcdRV64ParseBaseSigAndPubkeyBase)
    (bytes := btcdRV64ParseBaseSigAndPubkey) 5 rfl
  have back := sigCheck.2.1.trans entry.call.link
  have code := base.after first.kept
  obtain ⟨_, _, keyPtr, keyLen, keyCap, _, _, _, vm, _⟩ := first.saved
  obtain ⟨w, start, pc, top, thread, link, heap, engine, ptr, len, cap⟩ :=
    policyNext (r := v.regs) code.1 code.2.1 first.stack sigCheck.2.2.2.2.2.1
      vm keyPtr keyLen keyCap (readable (by decide)) (by decide)
  rw [← back] at start
  have ready := first.after top thread (by rw [heap]; exact ⟨fun _ _ _ => rfl, rfl⟩)
  have check := entry.parser.code (base := btcdRV64CheckPubKeyEncodingBase)
    (bytes := btcdRV64CheckPubKeyEncoding) 2 rfl
  obtain ⟨y, keyCheck, second⟩ := ready.check (.inr ⟨rfl, rfl⟩) pc (check.after ready.kept)
    (engine.trans entry.parser.engine) (by rw [link]; decide)
  have resume := keyCheck.2.1.trans link
  have finalCode := base.after second.kept
  obtain ⟨_, _, input, size, capacity, _⟩ := second.saved
  obtain ⟨out, finish, addr, rsp, g, ret, mem, x, n, z⟩ :=
    policyParse (r := y.regs) finalCode.1 finalCode.2.1 second.stack keyCheck.2.2.2.2.2.1
      input size capacity (readable (by decide)) (by decide)
  rw [← resume] at finish
  refine ⟨out, ⟨v, w, y, sigCheck, back, start, pc, engine, ptr, len, cap, keyCheck,
    resume, finish⟩, addr, ret, second.after rsp g (by
      rw [mem]; exact ⟨fun _ _ _ => rfl, rfl⟩), ⟨x, n, z⟩, ?_⟩
  rw [mem]
  exact PolicyFrame.trans (by rw [heap]; exact sigCheck.frame) keyCheck.frame

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
