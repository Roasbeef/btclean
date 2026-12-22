import BtcLean.Impl.ISA.RV64.EngineWitnessStripAt

/-!
  # The first tokenizer call in the legacy RV64 scriptCode filter

  Checked claims:
  * The ordinary path passes the original slice and target opcode
    through the linked call with return address +124.
  * The guard, stores and call reach Next on that entire slice at offset zero.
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

/-- The ordinary signing branch passes the post-deletion slice
and opcode 171 to the linked filter. -/
structure StripCall (v a : State) (code : List UInt8) : Prop where
  /-- The call belongs to this signing branch. -/
  trace : CheckedTrace permissions v a
  /-- The callee is the linked opcode filter. -/
  pc : a.pc = btcdRV64RemoveOpcodeRawBase
  /-- The saved return address is the signature helper's continuation. -/
  link : a.regs 1 = btcdRV64CalcSignatureHashBase + 124
  /-- The stack and thread belong to this call. -/
  caller : a.regs 2 = signingSP ∧ a.regs 27 = 0x6000
  /-- The source is the entire measured slice. -/
  args : a.regs 10 = v.regs 10 ∧ a.regs 11 = word code.length ∧ a.regs 12 = 25
  /-- The low byte is OP_CODESEPARATOR. -/
  op : a.regs 13 = -85
  /-- No memory was changed before the guard. -/
  mem : a.mem = v.mem
  /-- The selected caller supplies all script bytes and both methods. -/
  view : StripView (a.regs 10) code a.mem

/-- The selected signing layout reaches the linked separator filter. -/
theorem SigningCut.filterOfLayout {source : Memory} (cut : SigningCut u v 116)
    (entry : LegacyHashAt source body i h signature.data method j t u)
    (layout : SigningLayout source body i input sig h) (size : h.length = 20) :
    ∃ a, StripCall v a (keyHashCode h signature.data) := by
  have code := entry.code.after cut.kept
  obtain ⟨a, path, pc, link, sp, g, mem, data, len, cap, op⟩ :=
    callStrip (r := v.regs) code.1 code.2.1
  rw [← cut.pc] at path
  refine ⟨a, path, pc, link, ⟨sp.trans cut.caller.1, g.trans (cut.caller.2.trans entry.caller.2)⟩,
    ⟨data, len.trans (cut.script.2.1.trans entry.extent.2.1),
      cap.trans (cut.script.2.2.trans entry.extent.2.2)⟩, op, mem, ?_⟩
  rw [data, mem]
  exact cut.sourceOfLayout entry layout size

/-- The ordinary signing arm reaches the opcode filter on the actual
post-deletion script and supplies its complete measured bytes. -/
theorem SigningCut.filter (cut : SigningCut u v 116)
    (entry : LegacyHashAt (verifierMemory body i input sig h) body i h signature.data method j t u)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20) :
    ∃ a, StripCall v a (keyHashCode h signature.data) := by
  exact SigningCut.filterOfLayout cut entry (.fixture entry.tx unlock size input) size

/-- The nonempty branch initializes the local tokenizer and enters
Next at offset zero without changing the saved filter arguments. -/
theorem StripCall.firstToken (call : StripCall v a code) :
    ∃ s, CheckedTrace permissions a s ∧ StripFrame a.mem s.mem ∧
      StripAt (a.regs 10) code 0 s := by
  obtain ⟨mapped, ex, _⟩ := call.view.strip
  obtain ⟨sp, g⟩ := call.caller
  have safe : DisjointRead stripSP 225 btcdRV64RemoveOpcodeRawBase btcdRV64RemoveOpcodeRaw.size :=
    separate (by decide) (by decide +kernel) (by decide +kernel)
  have write : Span permissions.writable stripSP 225 := writable (by decide) (by decide)
  have pos : a.regs 11 ≠ 0 := by
    have bounds := call.view.size
    rw [call.args.2.1]
    intro eq
    have small := congrArg BitVec.toNat eq
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : code.length < 2^64)] at small
    exact bounds.1.ne' small
  obtain ⟨b, path, pc, stack, thr, mem, ptr, len, cap⟩ :=
    stripSave (r := a.regs) mapped ex safe write (by decide) sp
      (by rw [g]; exact ⟨by decide, readable (by decide)⟩)
      (by rw [g, call.view.guard, sp]; decide) pos
  rw [← call.pc] at path
  have saved : Framed a.mem b.mem stripSP 225 := by rw [mem]; exact stripSaved_frame
  obtain ⟨c, clear, loc, regs, heap⟩ :=
    stripClear (r := b.regs) (saved.mapped safe mapped) ex safe write (by decide) stack
  rw [← pc] at clear
  have cleared : Framed a.mem c.mem stripSP 225 := by
    rw [heap]
    exact Framed.write (by decide) saved
  obtain ⟨d, fields, next, top, thread, tok, empty, init⟩ :=
    stripSetup (r := c.regs) (cleared.mapped safe mapped) ex safe write (by decide)
      (by rw [regs]; exact stack)
  rw [← loc] at fields
  have state : d.mem = stripInitialized a.mem a.regs := by
    rw [init, heap, mem, regs]
    simp (config := { decide := true }) only [put, ↓reduceIte, ptr, len, cap]
    rfl
  have frame : StripFrame a.mem d.mem := by rw [state]; exact stripInitialized_frame
  obtain ⟨slots, fresh⟩ := stripInitialized_fields (m := a.mem) call.link call.args.2.1
    call.args.2.2 call.op
  rw [← state] at slots fresh
  have input : StripInput (a.regs 10) code 0 d.mem :=
    Scan.Fresh.input fresh frame.1 call.view.apart
      (separate (by decide) (by decide) (by decide)) call.view.disabled
      call.view.contents call.view.tables
  obtain ⟨s, step, effect, atNext⟩ := StripAt.invoke next top
    (by rw [thread, regs]; exact thr.trans g) (by rw [tok, regs]; rfl) empty
    (call.view.after frame) slots input
  exact ⟨s, ((path.trans clear).trans fields).trans step, frame.trans effect, atNext⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
