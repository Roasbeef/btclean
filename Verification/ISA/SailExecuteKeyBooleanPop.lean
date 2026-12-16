import SailExecuteKeyBooleanInput

/-!
  # The paired PopBool return

  The nested nipN and byte scan use the same memory image as the
  published stack header.

  Checked claims:
  * The linked return carries the original bit and no error.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open EngineWitness (permissions separate writable)
open PushFixture (ram below)
open BtcLean.Impl.ISA.Scan (Framed)
open NewEngine (SliceAt)
open EngineWitness.KeyHash (EqualCode truePointer equalWindow PlacedEqual checkSP checkPopSP
  CheckCall checkFramed CheckedBit)
open Execute (popFromStack)

set_option maxRecDepth 65536

variable {m : Memory} {sig h : List UInt8} {signature key : Script.Token} {s v out : State}

/-- The real pop reads the same comparison result from the third
slot, removes that slot and returns its bit without an error. -/
theorem popBoolean (done : PlacedEqual m sig h signature key v s out)
    (code : EqualCode out.mem) (guard : readLE out.mem (0x6000 + 16) 8 = 0x7000) :
    ∃ u, (∃ t, BooleanCall out t ∧ CheckCall out t ∧
      PairedReturnIn ram BooleanImages t (· = u)) ∧ CheckedBit s out u := by
  obtain ⟨t, before, call, loaded⟩ := verifyBoolean done code guard
  obtain ⟨ex, pop, _⟩ := loaded _ _ .pop
  obtain ⟨nx, nip, _⟩ := loaded _ _ .nip
  obtain ⟨_, pc, link, stack, thread, ptr, mem⟩ := id call
  have frame : Framed out.mem t.mem checkSP 104 := mem ▸ checkFramed _
  let bytes := booleanBytes (s.regs 10)
  let data := truePointer (s.regs 10)
  let cap := s.regs 10
  obtain ⟨slice, access, limit, outside, miss, apart, view, value⟩ := booleanInput done
  have header : SliceAt t.mem (StackPush.slot (EngineWitness.window 2) 2)
      data (word bytes.length) cap := by
    unfold SliceAt
    rw [frame, frame, frame]
    · exact slice
    all_goals apply separate <;> decide
  have write := (equalWindow 0 (by decide) 440 (by decide)).2.1
  have update : DataAccess permissions.writable (EngineWitness.window 0 + 288 + 8) 8 := by
    rw [BitVec.add_assoc]
    exact Spend.rvSlot write (by decide) (by decide) (by decide) (by decide)
  obtain ⟨last, u, path, decoded, step, back, sp, g, heap, bit, no, nil⟩ :=
    popFromStack (p := booleanPolicy) (r := t.regs) (sp := checkPopSP)
      (vm := EngineWitness.window 0 + 288)
      (d := 2) (bytes := bytes) (by decide)
      pop (member_access .pop ex)
      (separate (by decide) (by decide +kernel) (by decide))
      nip (member_access .nip nx)
      (separate (by decide) (by decide +kernel) (by decide))
      (writable (by decide) (by decide)) (below (by decide)) (by decide)
      (by rw [stack]; decide) (by decide)
      (by rw [thread]; exact ⟨by decide, below (by decide)⟩)
      (by rw [thread]; exact separate (by decide) (by decide) (by decide))
      (by rw [thread, frame _ _ (separate (by decide) (by decide) (by decide)), guard]; decide)
      (heapRead (by decide) (by decide)) (by decide) update
      (heapRead (by decide) (by decide)) (by decide)
      (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide)) ptr
      ((frame _ _ (separate (by decide) (by decide) (by decide))).trans done.main.1)
      ((frame _ _ (separate (by decide) (by decide) (by decide))).trans done.main.2.1)
      header access limit outside miss (fun j hj => (frame.byte apart hj).trans (view j hj))
      (by rw [link]; decide)
  rw [← pc] at path
  rw [mem, link] at heap
  have pair := booleanReturn (t := u) loaded ⟨last, u, path, decoded, step, rfl⟩
  exact ⟨u, ⟨t, before, call, pair.2⟩, ⟨t, call, pair.1⟩, back.trans link, sp.trans stack,
    g.trans thread, bit.trans value, no, nil, heap⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.popBoolean

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
