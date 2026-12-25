import BtcLean.Impl.ISA.X86.GoInputs
import BtcLean.Impl.ISA.X86.OpCheckSigImage

/-!
  # The linked program after some steps

  Checked claims:
  * The code and the constants of a signature check are still loaded in every
    later memory of the run, and they stay inputs.
-/

namespace BtcLean.Impl.ISA.X86.OpCheckSig

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)

variable {p : Permissions} {H : GoHeap} {a : StackArea} {g : Word} {I J : Word → Prop}
  {start m : Memory}

/-- Linked code in the later memory. -/
theorem _root_.BtcLean.Impl.ISA.X86.Linked.later {t : Word × Array (BitVec 8)}
    (h : Linked p I start t) (f : GoFrame p H a g I start m) (sub : ∀ x, I x → J x) :
    Linked p J m t := ⟨h.1, h.2.1.mono sub, h.now f⟩

/-- A linked constant in the later memory. -/
theorem _root_.BtcLean.Impl.ISA.Constant.later {t : Word × Array (BitVec 8)}
    (h : Constant p I start t) (f : GoFrame p H a g I start m) (sub : ∀ x, I x → J x) :
    Constant p J m t := ⟨h.1, h.2.1.mono sub, h.now f⟩

/-- The program is loaded in the later memory `m`. More addresses may be
inputs. -/
theorem Image.now (h : Image p I start) (f : GoFrame p H a g I start m) (sub : ∀ x, I x → J x) :
    Image p J m where
  user := h.user
  code t mem := (h.code t mem).later f sub
  driver t mem := (h.driver t mem).later f sub
  writers t mem := (h.writers t mem).later f sub
  lenders t mem := (h.lenders t mem).later f sub
  tags t mem := (h.tags t mem).later f sub
  data t mem := (h.data t mem).later f sub
  types t mem := (h.types t mem).later f sub
  orders t mem := (h.orders t mem).later f sub
  opcodes := {
    slot := h.opcodes.slot.mono fun x one => ⟨one.1, sub x one.2⟩
    records := h.opcodes.records.mono fun x one => ⟨one.1, sub x one.2⟩
    hits := h.opcodes.hits.mono fun x one => ⟨one.1, sub x one.2⟩
    barrier := h.opcodes.barrier.mono fun x one => ⟨one.1, sub x one.2⟩
    live := (h.opcodes.now f).1
    off := (h.opcodes.now f).2 }
  cell := h.cell.mono fun x one => ⟨one.1, sub x one.2⟩

end BtcLean.Impl.ISA.X86.OpCheckSig
