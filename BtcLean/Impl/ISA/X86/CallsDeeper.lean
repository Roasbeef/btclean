import BtcLean.Impl.ISA.X86.GoType
import BtcLean.Impl.ISA.X86.ShaCalls

/-!
  # Library contracts for callers with more stack on x86-64

  A contract names the stack bytes that a call needs. A caller with more free
  stack and with more room in the heap may use the same contract.

  Checked claims:
  * The contracts of the allocator and of the SHA-256 digest hold for every
    larger stack depth. The bound for the heap may grow too.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages

variable {p : Permissions} {lib : Library} {H : GoHeap} {d e top fee more : Nat} {base : Word}
  {code : Array (BitVec 8)} {I : Word → Prop} {start : Memory} {s : State}

/-- An entry with more stack than a call needs. -/
theorem GoEnter.shallow (h : GoEnter p H e top base code I start s) (le : d ≤ e) :
    GoEnter p H d top base code I start s :=
  { h with frame := h.frame.enter le le_rfl }

/-- The allocator serves callers with more stack. -/
theorem GoType.Makes.deeper (h : GoType.Makes p lib H d) (le : d ≤ e) : GoType.Makes p lib H e :=
  fun k I start s enter => h k I start s (enter.shallow le)

/-- A result with a higher bound for the heap. -/
private theorem Answers.mono {P Q : State → Prop} (h : Answers lib s P) (sub : ∀ t, P t → Q t) :
    Answers lib s Q := ⟨h.1, h.2.1, fun t reply => sub t (h.2.2 t reply)⟩

/-- The digest serves callers with more stack and more room in the heap. -/
theorem ShaCalls.deeper (h : ShaCalls p lib H d fee) (le : d ≤ e) (fees : fee ≤ more) :
    ShaCalls p lib H e more where
  write I start msg input s enter sink short size cap source clear bytes :=
    h.write I start msg input s (enter.shallow le) (sink.enter enter.frame le le_rfl) short size
      cap (source.enter enter.frame le le_rfl) clear bytes
  sum I start msg s enter sink short none room :=
    (h.sum I start msg s (enter.shallow le) (sink.enter enter.frame le le_rfl) short none
      (fees.trans room)).mono fun _ ⟨back, len, cap, read, fresh, live, bytes, effect⟩ =>
        ⟨back, len, cap, read, fresh, live, bytes, effect.weaken fees⟩
  single I start input s enter short size cap source bytes :=
    h.single I start input s (enter.shallow le) short size cap (source.enter enter.frame le le_rfl)
      bytes
  assertion I start s enter cell type cached room :=
    (h.assertion I start s (enter.shallow le) cell type cached (fees.trans room)).mono
      fun _ ⟨back, table, effect⟩ => ⟨back, table, effect.weaken fees⟩

end BtcLean.Impl.ISA.X86
