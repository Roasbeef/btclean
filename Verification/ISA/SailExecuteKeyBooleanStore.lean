import SailExecuteKeyBooleanReady

/-!
  # Publishing the RV64 Script Boolean

  After either branch, the checked room test reads the current
  engine pointer and remaining depth. Pair the actual slot store,
  then follow the saved return link.

  Checked claims:
  * The one-byte or empty slice reaches the original stack and
    opcodeEqual returns to the enclosing verifier.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open EngineWitness (old live permissions separate)
open PushFixture (ram below)
open NewEngine (Setup SliceAt)
open EngineWitness.KeyHash (EqualCode equalSP Compared ReadyEqual equalWindow EqualStored)
open Execute (equalRoom storeEqual leaveEqual)

set_option maxRecDepth 65536

variable {h : List UInt8} {key : Script.Token} {s t v : State}

/-- The paired room check, stack write and return end at the
original opcodeEqualVerify continuation with three live items. -/
theorem booleanStored (ready : ReadyEqual s t) (seen : Compared h key v s)
    (code : EqualCode v.mem) (env : Setup permissions live old v.mem)
    (head : SliceAt v.mem (EngineWitness.window 0 + 288) (EngineWitness.window 2) 4 1003) :
    ∃ out, EqualStored s t out ∧ PairedReturnIn ram BooleanImages t (· = out) := by
  have loaded := booleanLoaded ((code.after seen.kept).after ready.kept)
  obtain ⟨ex, image, _⟩ := loaded _ _ .equal
  have access : TextAccess booleanPolicy btcdRV64OpcodeEqualBase btcdRV64OpcodeEqual.size :=
    member_access .equal ex
  have setup := (env.after seen.kept).after ready.kept
  have saved := seen.saved
  have recv := (ready.frame _ _ (separate (by decide) (by decide) (by decide))).trans saved.1
  obtain ⟨u, enter, pc, stack, thread, vm, len, array, depth, data, mem⟩ :=
    equalRoom (p := booleanPolicy) (r := t.regs) (d := 2) (slots := 1003) image access ready.2.2.1
      ⟨by decide, below (by decide)⟩ recv (heapRead (by decide) (by decide)) (by decide)
      (ready.head seen head) (by decide) (by decide)
  rw [← ready.2.1] at enter
  have items : Span permissions.writable (StackPush.slot (EngineWitness.window 2) 2) 24 :=
    (equalWindow 2 (by decide) 72 (by decide)).2.1.field 48 24 (by decide)
  obtain ⟨z, update, endAt, top, g, effect⟩ := storeEqual
    (p := booleanPolicy) (enter.mapped image access.2) access
    (separate (by decide) (by decide +kernel) (by decide))
    (separate (by decide) (by decide +kernel) (by decide))
    (equalWindow 0 (by decide) 440 (by decide)).2.1 (by decide) items (by decide)
    (separate (by decide) (by decide) (by decide))
    (separate (by decide) (by decide) (by decide)) ⟨setup.flag.1, below (by decide)⟩
    (mem.symm ▸ setup.disabled)
    vm array depth
  rw [← pc] at update
  rw [mem, data, len, ready.2.2.2.2.1, ready.2.2.2.2.2] at effect
  have link : readLE z.mem equalSP 8 = btcdRV64OpcodeEqualVerifyBase + 54 := by
    rw [effect, StackPush.read, ready.frame, saved.2.1] <;> apply separate <;> decide
  have path : CheckedTrace booleanPolicy t z := enter.trans update
  obtain ⟨last, out, tail, decoded, step, back, sp, sg, heap, nil, value⟩ :=
    leaveEqual (p := booleanPolicy) (path.mapped image access.2) access (top.trans stack)
      link (by decide) ⟨by decide, below (by decide)⟩
  rw [← endAt] at tail
  have run := booleanReturn (t := out) loaded ⟨last, out, path.trans tail, decoded, step, rfl⟩
  exact ⟨out, ⟨run.1, back, sp, sg.trans (g.trans (thread.trans ready.2.2.2.1)),
    nil, value, heap.trans effect⟩, run.2⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.booleanStored

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
