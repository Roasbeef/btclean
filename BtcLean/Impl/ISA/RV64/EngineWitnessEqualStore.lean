import BtcLean.Impl.ISA.RV64.EngineWitnessEqualReady

/-!
  # The RV64 equality push and return

  Checked claims:
  * The initial receiver has two live slots and room for a third.
  * Both branches store their actual result header and use the
    saved link for the nil return to opcodeEqualVerify +54.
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


/-- Each fixed window is disjoint from the original live data. -/
theorem equalWindow (j : Nat) (hj : j ≤ 6) (n : Nat) (fit : n ≤ 0x10000) :
    Allocated permissions live old (window j) n :=
  Before.allocate (fun _ h => h.1.trans_le (by rw [address hj]; omega)) hj fit

/-- The handler executes its own RET after storing the header
corresponding to the bit returned in x10. -/
def EqualStored (s t out : State) : Prop :=
  Returns permissions t (· = out) ∧ out.pc = btcdRV64OpcodeEqualVerifyBase + 54 ∧
  out.regs 2 = verifySP ∧ out.regs 27 = 0x6000 ∧ out.regs 10 = 0 ∧ out.regs 11 = 0 ∧
  out.mem = StackPush.write t.mem (window 0) (window 2) 2
    (truePointer (s.regs 10)) (s.regs 10) (s.regs 10)

/-- The single-byte write on a match also misses the engine header. -/
theorem ReadyEqual.head (ready : ReadyEqual s t) (seen : Compared h key v s)
    (head : SliceAt v.mem (window 0 + 288) (window 2) 4 1003) :
    SliceAt t.mem (window 0 + 288) (window 2) 2 1003 := by
  obtain ⟨ptr, len, cap⟩ := seen.main head
  refine ⟨(ready.frame _ _ ?_).trans ptr, (ready.frame _ _ ?_).trans len,
    (ready.frame _ _ ?_).trans cap⟩
  all_goals apply separate <;> decide

/-- Both branches use the recovered receiver, the actual disabled
barrier and the saved link to return to the wrapper. -/
theorem ReadyEqual.place (ready : ReadyEqual s t) (seen : Compared h key v s)
    (code : EqualCode v.mem) (env : Setup permissions live old v.mem)
    (head : SliceAt v.mem (window 0 + 288) (window 2) 4 1003) :
    ∃ out, EqualStored s t out := by
  have image := ((code.after seen.kept).after ready.kept).equal
  have setup := (env.after seen.kept).after ready.kept
  have saved := seen.saved
  have recv := (ready.frame _ _ (separate (by decide) (by decide) (by decide))).trans saved.1
  obtain ⟨u, enter, pc, stack, thread, vm, len, array, depth, data, mem⟩ :=
    equalRoom (r := t.regs) (d := 2) (slots := 1003) image.1 image.2.1 ready.2.2.1
      ⟨by decide, readable (by decide)⟩ recv (readable (by decide)) (by decide)
      (ready.head seen head) (by decide) (by decide)
  rw [← ready.2.1] at enter
  have items : Span permissions.writable (StackPush.slot (window 2) 2) 24 :=
    (equalWindow 2 (by decide) 72 (by decide)).2.1.field 48 24 (by decide)
  obtain ⟨z, update, endAt, top, g, effect⟩ := storeEqual
    (enter.mapped image.1 image.2.1.2) image.2.1
    (separate (by decide) (by decide +kernel) (by decide))
    (separate (by decide) (by decide +kernel) (by decide))
    (equalWindow 0 (by decide) 440 (by decide)).2.1 (by decide) items (by decide)
    (separate (by decide) (by decide) (by decide))
    (separate (by decide) (by decide) (by decide)) setup.flag (mem.symm ▸ setup.disabled)
    vm array depth
  rw [← pc] at update
  rw [mem, data, len, ready.2.2.2.2.1, ready.2.2.2.2.2] at effect
  have link : readLE z.mem equalSP 8 = btcdRV64OpcodeEqualVerifyBase + 54 := by
    rw [effect, StackPush.read, ready.frame, saved.2.1] <;> apply separate <;> decide
  have path : CheckedTrace permissions t z := enter.trans update
  obtain ⟨last, out, tail, decoded, step, back, sp, sg, heap, nil, value⟩ :=
    leaveEqual (path.mapped image.1 image.2.1.2) image.2.1 (top.trans stack)
      link (by decide) ⟨by decide, readable (by decide)⟩
  rw [← endAt] at tail
  exact ⟨out, ⟨last, out, path.trans tail, decoded, step, rfl⟩, back, sp,
    sg.trans (g.trans (thread.trans ready.2.2.2.1)), nil, value, heap.trans effect⟩


end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
