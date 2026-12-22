import BtcLean.Impl.ISA.RV64.EngineWitnessSigOrigin
import BtcLean.Impl.ISA.RV64.ExecuteSigLeave

/-!
  # RV64 CHECKSIG publishes a Boolean result

  Checked claims:
  * The actual receiver and engine flags select the nil slice.
  * The checked stores and epilogue return nil to the dispatcher
    after writing either selected slice into the first main-stack slot.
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

variable {e p f : State}

/-- CHECKSIG returns nil with the canonical empty slice at stack index zero. -/
def SigStored (e f : State) : Prop :=
  Returns permissions e (· = f) ∧ f.pc = btcdRV64DispatchOpcodeBase + 2760 ∧
  f.regs 2 = dispatchBase old ∧ f.regs 27 = 0x6000 ∧ f.regs 10 = 0 ∧ f.regs 11 = 0 ∧
  f.mem = StackPush.write e.mem (window 0) (window 2) 0 0 0 0

/-- With NULLFAIL clear, the parse failure selects the nil pointer and zero length
without invoking the signature verifier. -/
theorem Skipped.emptySliceWith {bits : Word} (skip : Skipped signature p e)
    (orig : SigOrigin a e bits)
    (mask : (bits &&& 512) = 0)
    (code : CheckSigCode a.mem) :
    CheckedArrives permissions e (fun t =>
      t.pc = btcdRV64OpcodeCheckSigBase + 2196 ∧ t.regs 2 = checkSigSP ∧
      t.regs 27 = 0x6000 ∧ t.regs 16 = window 0 ∧ t.regs 10 = 0 ∧
      t.regs 5 = 0 ∧ t.mem = e.mem) := by
  have image := code.handler.after orig.kept
  obtain ⟨u, enter, pc, stack, thread, vm, result, mem⟩ :=
    sigContext (r := e.regs) image.1 image.2.1 (readable (by decide)) (by decide)
      skip.args.1 skip.result.1 orig.legacy
  rw [← skip.pc] at enter
  obtain ⟨v, next, last, sp, g, recv, ptr, len, heap⟩ :=
    sigFalseWith (enter.mapped image.1 image.2.1.2) image.2.1
      (readable (by decide)) (by decide) vm result (mem.symm ▸ orig.flags) mask
  rw [← pc] at next
  exact ⟨v, enter.trans next, last, sp.trans (stack.trans skip.top.1),
    g.trans (thread.trans skip.top.2), recv, ptr, len, heap.trans mem⟩

/-- The clear-flag engine selects a nil slice after a failed parse. -/
theorem Skipped.emptySlice (skip : Skipped signature p e)
    (orig : SigOrigin a e) (code : CheckSigCode a.mem) :
    CheckedArrives permissions e (fun t =>
      t.pc = btcdRV64OpcodeCheckSigBase + 2196 ∧ t.regs 2 = checkSigSP ∧
      t.regs 27 = 0x6000 ∧ t.regs 16 = window 0 ∧ t.regs 10 = 0 ∧
      t.regs 5 = 0 ∧ t.mem = e.mem) :=
  skip.emptySliceWith orig (by decide) code

/-- The handler publishes the given result slice and returns nil to its caller. -/
def SigPlaced (e f : State) (addr width : Word) : Prop :=
  Returns permissions e (· = f) ∧ f.pc = btcdRV64DispatchOpcodeBase + 2760 ∧
  f.regs 2 = dispatchBase old ∧ f.regs 27 = 0x6000 ∧ f.regs 10 = 0 ∧ f.regs 11 = 0 ∧
  f.mem = StackPush.write e.mem (window 0) (window 2) 0 addr width width

/-- The checked stack update publishes the slice selected at the room check
and the handler returns through the original dispatcher link. -/
theorem SigOrigin.placeWith {bits : Word} (orig : SigOrigin a e bits) {addr width : Word}
    (code : CheckSigCode a.mem) (env : Setup permissions live old a.mem)
    (saved : readLE e.mem checkSigSP 8 = btcdRV64DispatchOpcodeBase + 2760)
    (selected : CheckedArrives permissions e (fun t =>
      t.pc = btcdRV64OpcodeCheckSigBase + 2196 ∧ t.regs 2 = checkSigSP ∧
      t.regs 27 = 0x6000 ∧ t.regs 16 = window 0 ∧ t.regs 10 = addr ∧
      t.regs 5 = width ∧ t.mem = e.mem)) :
    ∃ f, SigPlaced e f addr width := by
  obtain ⟨t, start, atRoom, frame, goroutine, engine, ptr, size, before⟩ := selected
  have image := code.handler.after orig.kept
  have setup := env.after orig.kept
  obtain ⟨u, enter, pc, stack, thread, vm, len, array, depth, data, mem⟩ :=
    sigRoom (d := 0) (slots := 1003) (start.mapped image.1 image.2.1.2) image.2.1
      engine (readable (by decide)) (by decide) (before.symm ▸ orig.header)
      (by decide) (by decide)
  rw [← atRoom] at enter
  have items : Span permissions.writable (StackPush.slot (window 2) 0) 24 :=
    (equalWindow 2 (by decide) 24 (by decide)).2.1
  have tested : CheckedTrace permissions e u := start.trans enter
  obtain ⟨z, update, endAt, top, g, effect⟩ := storeSig
    (tested.mapped image.1 image.2.1.2) image.2.1
    (separate (by decide) (by decide +kernel) (by decide))
    (separate (by decide) (by decide +kernel) (by decide))
    (equalWindow 0 (by decide) 440 (by decide)).2.1 (by decide) items (by decide)
    (separate (by decide) (by decide) (by decide))
    (separate (by decide) (by decide) (by decide)) setup.flag
    ((mem.trans before).symm ▸ setup.disabled) vm array depth
  rw [← pc] at update
  rw [mem, before, data, len, ptr, size] at effect
  have link : readLE z.mem checkSigSP 8 = btcdRV64DispatchOpcodeBase + 2760 := by
    rw [effect, StackPush.read, saved] <;> apply separate <;> decide
  have path : CheckedTrace permissions e z := tested.trans update
  obtain ⟨last, out, tail, decoded, step, back, sp, sg, heap, nil, value⟩ :=
    leaveCheckSig (path.mapped image.1 image.2.1.2) image.2.1
      (top.trans (stack.trans frame)) link (by decide) ⟨by decide, readable (by decide)⟩
  rw [← endAt] at tail
  exact ⟨out, ⟨last, out, path.trans tail, decoded, step, rfl⟩, back, sp,
    sg.trans (g.trans (thread.trans goroutine)), nil, value, heap.trans effect⟩

/-- The clear-flag caller writes the selected slice. -/
theorem SigOrigin.place (orig : SigOrigin a e) {addr width : Word}
    (code : CheckSigCode a.mem) (env : Setup permissions live old a.mem)
    (saved : readLE e.mem checkSigSP 8 = btcdRV64DispatchOpcodeBase + 2760)
    (selected : CheckedArrives permissions e (fun t =>
      t.pc = btcdRV64OpcodeCheckSigBase + 2196 ∧ t.regs 2 = checkSigSP ∧
      t.regs 27 = 0x6000 ∧ t.regs 16 = window 0 ∧ t.regs 10 = addr ∧
      t.regs 5 = width ∧ t.mem = e.mem)) :
    ∃ f, SigPlaced e f addr width :=
  orig.placeWith code env saved selected

/-- The selected handler writes the zero-length header and returns
through its own link after checking room and the write barrier. -/
theorem Skipped.storeWith {bits : Word} (skip : Skipped signature p e) (orig : SigOrigin a e bits)
    (mask : (bits &&& 512) = 0)
    (code : CheckSigCode a.mem) (env : Setup permissions live old a.mem) :
    ∃ f, SigStored e f := by
  exact orig.placeWith code env skip.link (skip.emptySliceWith orig mask code)

/-- A failed parse writes the nil slice with the clear-flag engine. -/
theorem Skipped.store (skip : Skipped signature p e) (orig : SigOrigin a e)
    (code : CheckSigCode a.mem) (env : Setup permissions live old a.mem) :
    ∃ f, SigStored e f :=
  skip.storeWith orig (by decide) code env

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
