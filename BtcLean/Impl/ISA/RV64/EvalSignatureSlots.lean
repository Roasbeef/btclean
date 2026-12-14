import BtcLean.Impl.ISA.RV64.EvalEntry

/-!
  # The four RV64 interpreter words passed to EvalChecksig

  The script start, flags, execution data and checker occupy separate
  eight-byte words. The version travels in s5.

  Checked claims:
  * A write preserving those words preserves the four call arguments.
-/

namespace BtcLean.Impl.ISA.RV64.Eval

open BtcLean.Impl.Btcd.RiscV

/-- The four interpreter slots hold the arguments of the locking script. -/
def SigSlots (r : Nat → Word) (sp data : Word) (m : Memory) : Prop :=
  readLE m (sp + 48) 8 = data ∧ readLE m (sp + 56) 8 = r 12 ∧
  readLE m (sp + 80) 8 = r 15 ∧ readLE m (sp + 88) 8 = r 13

/-- The four interpreter slots survive a memory update. -/
def SigKept (sp : Word) (m heap : Memory) : Prop :=
  readLE heap (sp + 48) 8 = readLE m (sp + 48) 8 ∧
  readLE heap (sp + 56) 8 = readLE m (sp + 56) 8 ∧
  readLE heap (sp + 80) 8 = readLE m (sp + 80) 8 ∧
  readLE heap (sp + 88) 8 = readLE m (sp + 88) 8

/-- Each saved argument survives a write that preserves the four slots. -/
theorem SigSlots.after {r : Nat → Word} {sp data : Word} {m heap : Memory}
    (h : SigSlots r sp data m) (keep : SigKept sp m heap) : SigSlots r sp data heap :=
  ⟨keep.1.trans h.1, keep.2.1.trans h.2.1, keep.2.2.1.trans h.2.2.1,
    keep.2.2.2.trans h.2.2.2⟩

/-- The saved arguments and the base version are available for a signature check. -/
def SigInputs (r : Nat → Word) (sp data : Word) (t : State) : Prop :=
  t.regs 21 = 0 ∧ SigSlots r sp data t.mem

end BtcLean.Impl.ISA.RV64.Eval
