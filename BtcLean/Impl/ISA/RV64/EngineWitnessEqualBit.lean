import BtcLean.Impl.ISA.RV64.EngineWitnessEqualCheck

/-!
  # Testing the equality slice on RV64

  Checked claims:
  * The nil slice decodes as false, and the byte one decodes as true.
  * The linked PopBool returns exactly the earlier comparison bit
    and leaves depth two after the nested nipN call.
-/
namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {m : Memory} {u back : State}

open BtcLean.Impl.ISA.Scan (Framed)

variable {t w : State}

variable {v s out : State}

variable {heap : Memory} {n : Nat}

variable {a b c q z : State} {x : Word}


/-- The two possible result headers denote the Script values
empty and one, and the actual bytes encode the comparison bit. -/
theorem PlacedEqual.boolean (done : PlacedEqual m sig h signature key v s out) :
    ∃ bytes : List UInt8, ∃ data cap,
      SliceAt out.mem (StackPush.slot (window 2) 2) data (word bytes.length) cap ∧
      Span permissions.readable data bytes.length ∧ bytes.length < 2 ^ 63 ∧
      DisjointRead checkPopSP 160 data bytes.length ∧
      DisjointRead (window 0 + 288 + 8) 8 data bytes.length ∧
      DisjointRead checkSP 104 data bytes.length ∧
      (∀ j (hj : j < bytes.length), out.mem (data + word j) = bytes[j].toBitVec) ∧
      (if Script.castToBool bytes then (1 : Word) else 0) = s.regs 10 := by
  have slice := done.result
  rcases done.seen.2.2.2.2.2.2.1 with no | yes
  · rw [no] at slice
    refine ⟨[], 0, 0, slice, readable (by decide), by decide, ?_, ?_, ?_, ?_, no.symm⟩
    · exact separate (by decide) (by decide) (by decide)
    · exact separate (by decide) (by decide) (by decide)
    · exact separate (by decide) (by decide) (by decide)
    · intro j hj
      simp at hj
  rw [yes] at slice
  refine ⟨[1], window 6, 1, slice, readable (by decide), by decide, ?_, ?_, ?_, ?_, yes.symm⟩
  · exact separate (by decide) (by decide) (by decide)
  · exact separate (by decide) (by decide) (by decide)
  · exact separate (by decide) (by decide) (by decide)
  · intro j hj
    have : j = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hj)
    subst j
    exact done.value yes

/-- The nested frame stores the verification link and reduces the
main stack to its original pair of unlocking items. -/
def checkedMemory (m : Memory) : Memory :=
  poppedAt (checkSaved m) checkPopSP (window 0 + 288) (btcdRV64AbstractVerifyBase + 54) 2

/-- The real PopBool return has no error and carries the comparison bit. -/
def CheckedBit (s out u : State) : Prop :=
  (∃ t, CheckCall out t ∧ Returns permissions t (· = u)) ∧
  u.pc = btcdRV64AbstractVerifyBase + 54 ∧ u.regs 2 = checkSP ∧ u.regs 27 = 0x6000 ∧
  u.regs 10 = s.regs 10 ∧ u.regs 11 = 0 ∧ u.regs 12 = 0 ∧ u.mem = checkedMemory out.mem

/-- The linked pop retrieves and scans the third item from the same
stack array. Its return bit is the one produced by runtime.memequal. -/
theorem PlacedEqual.checkBit (done : PlacedEqual m sig h signature key v s out)
    (code : EqualCode out.mem) (guard : readLE out.mem (0x6000 + 16) 8 = 0x7000) :
    ∃ u, CheckedBit s out u := by
  obtain ⟨t, call⟩ := done.verify code guard
  obtain ⟨_, pc, link, stack, thread, ptr, mem⟩ := id call
  have frame : Framed out.mem t.mem checkSP 104 := mem ▸ checkFramed _
  obtain ⟨bytes, data, cap, slice, access, limit, outside, miss, apart, view, value⟩ := done.boolean
  have header : SliceAt t.mem (StackPush.slot (window 2) 2) data (word bytes.length) cap := by
    unfold SliceAt
    rw [frame, frame, frame]
    · exact slice
    all_goals apply separate <;> decide
  have write := (equalWindow 0 (by decide) 440 (by decide)).2.1
  have update : DataAccess permissions.writable (window 0 + 288 + 8) 8 := by
    rw [BitVec.add_assoc]
    exact Spend.rvSlot write (by decide) (by decide) (by decide) (by decide)
  obtain ⟨last, u, path, decoded, step, back, sp, g, heap, bit, no, nil⟩ :=
    popFromStack (r := t.regs) (sp := checkPopSP) (vm := window 0 + 288)
      (d := 2) (bytes := bytes) (by decide)
      (call.trace.mapped code.pop.1 code.pop.2.1.2) code.pop.2.1
      (separate (by decide) (by decide +kernel) (by decide))
      (call.trace.mapped code.nip.1 code.nip.2.1.2) code.nip.2.1
      (separate (by decide) (by decide +kernel) (by decide))
      (writable (by decide) (by decide)) (readable (by decide)) (by decide)
      (by rw [stack]; decide) (by decide)
      (by rw [thread]; exact ⟨by decide, readable (by decide)⟩)
      (by rw [thread]; exact separate (by decide) (by decide) (by decide))
      (by rw [thread, frame _ _ (separate (by decide) (by decide) (by decide)), guard]; decide)
      (readable (by decide)) (by decide) update (readable (by decide)) (by decide)
      (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide)) ptr
      ((frame _ _ (separate (by decide) (by decide) (by decide))).trans done.main.1)
      ((frame _ _ (separate (by decide) (by decide) (by decide))).trans done.main.2.1)
      header access limit outside miss (fun j hj => (frame.byte apart hj).trans (view j hj))
      (by rw [link]; decide)
  rw [← pc] at path
  rw [mem, link] at heap
  exact ⟨u, ⟨t, call, last, u, path, decoded, step, rfl⟩, back.trans link, sp.trans stack,
    g.trans thread, bit.trans value, no, nil, heap⟩


end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
