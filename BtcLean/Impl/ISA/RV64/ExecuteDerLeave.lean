import BtcLean.Impl.ISA.RV64.ExecuteSigLeave

/-!
  # RV64 positive errors.As branch in CHECKSIG

  The linked handler reloads its own saved interface when the class
  test succeeds. The pointer returned to the dispatcher is the source
  box, even though errors.As also assigns a copy to its target.

  Checked claims:
  * The positive class test selects the early non-nil return.
  * The handler restores its caller and returns both original spills.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.Tokenizer
open TokenizerImages

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word}
  {sp : Word}

/-- A positive answer of errors.As takes the checked early RET with both
interface words read back from the CHECKSIG handler's own frame. -/
theorem leaveDerErrorWith {back : Word}
    (code : Mapped btcdRV64OpcodeCheckSigBase btcdRV64OpcodeCheckSig m)
    (ex : TextAccess p btcdRV64OpcodeCheckSigBase btcdRV64OpcodeCheckSig.size)
    (read : Span p.readable sp 1104) (aligned : sp.toNat % 8 = 0)
    (top : r 2 = sp) (yes : r 10 &&& 0xff = 1)
    (link : readLE m sp 8 = back) (even : back &&& ~~~1 = back) :
    RunToRet (some p) ⟨btcdRV64OpcodeCheckSigBase + 2016, r, m⟩ (fun t =>
      t.pc = back ∧ t.regs 2 = sp + 1056 ∧
      t.regs 27 = r 27 ∧ t.mem = m ∧
      t.regs 10 = readLE m (sp + 384) 8 ∧ t.regs 11 = readLE m (sp + 728) 8) := by
  have access : Need (some p)
      (fun p => TextAccess p btcdRV64OpcodeCheckSigBase btcdRV64OpcodeCheckSig.size) :=
    Need.some.mpr ex
  rv_block code
  rw [yes, ite_eq_left (by decide)]
  rv_block code
  rw [top, link]
  exact ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide),
    Spend.rvSlot read aligned (by decide) (by decide) (by decide),
    ⟨aligned, by simpa using read.field 0 8 (by decide)⟩, even,
    rfl, trivial, trivial, rfl, rfl⟩

/-- Returning one from errors.As takes the checked early RET with
both interface words read back from the CHECKSIG handler's own frame. -/
theorem leaveDerError (code : Mapped btcdRV64OpcodeCheckSigBase btcdRV64OpcodeCheckSig m)
    (ex : TextAccess p btcdRV64OpcodeCheckSigBase btcdRV64OpcodeCheckSig.size)
    (read : Span p.readable sp 1104) (aligned : sp.toNat % 8 = 0)
    (top : r 2 = sp) (yes : r 10 = 1)
    (link : readLE m sp 8 = btcdRV64DispatchOpcodeBase + 2760) :
    RunToRet (some p) ⟨btcdRV64OpcodeCheckSigBase + 2016, r, m⟩ (fun t =>
      t.pc = btcdRV64DispatchOpcodeBase + 2760 ∧ t.regs 2 = sp + 1056 ∧
      t.regs 27 = r 27 ∧ t.mem = m ∧
      t.regs 10 = readLE m (sp + 384) 8 ∧ t.regs 11 = readLE m (sp + 728) 8) :=
  leaveDerErrorWith code ex read aligned top (by rw [yes]; rfl) link (by decide)

end BtcLean.Impl.ISA.RV64.Execute
