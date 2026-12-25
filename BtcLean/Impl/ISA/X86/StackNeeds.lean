import BtcLean.Impl.ISA.StackImages
import BtcLean.Impl.ISA.X86.GoBoxes
import BtcLean.Impl.ISA.X86.SliceCopy

/-!
  # What btcd's stack methods need on x86-64

  Every stack method ends in nipN or in a push. nipN calls the runtime to move
  slice records and to allocate a script error. This module collects the linked
  code and the runtime contracts for that, and it names the error that the
  methods return for a stack that is too short.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The linked code that removes a stack item, and the contracts of the
runtime. The allocator gets `d` bytes of the stack. -/
structure StackNeeds (p : Permissions) (lib : Library) (H : GoHeap) (d : Nat) (I : Word → Prop)
    (start : Memory) : Prop where
  /-- The code of nipN. -/
  nip : Linked p I start (btcdAMD64NipNBase, btcdAMD64NipN)
  /-- The runtime copies slice records. -/
  slices : SliceCopy.Needs p lib H I start
  /-- The code that converts an error. -/
  box : Linked p I start (btcdAMD64ConvTBase, btcdAMD64ConvT)
  /-- The library serves the conversion. -/
  boxes : Boxes p lib H d
  /-- The descriptor of the script error. -/
  type : Constant p I start (btcdAMD64ScriptErrorTypeBase, btcdAMD64ScriptErrorType)

/-- The two words of an error interface name a new script error. Its code is
that of an invalid stack operation. -/
def StackFault (p : Permissions) (H : GoHeap) (table value : Word) (m heap : Memory) : Prop :=
  table = btcdAMD64ErrorITabBase ∧ ∃ ptr len, NewError p H value (word 28) ptr len m heap

/-- The error is not nil. -/
theorem StackFault.ne_nil {p : Permissions} {H : GoHeap} {table value : Word} {m heap : Memory}
    (h : StackFault p H table value m heap) : table ≠ 0 := by
  rw [h.1]
  decide

/-- The error was already new before some earlier steps. -/
theorem StackFault.before {p : Permissions} {H : GoHeap} {table value : Word}
    {start m heap : Memory} {cost : Nat} (h : StackFault p H table value m heap)
    (grown : H.Grown cost start m) : StackFault p H table value start heap :=
  ⟨h.1, h.2.choose, h.2.choose_spec.choose, h.2.choose_spec.choose_spec.before grown⟩

end BtcLean.Impl.ISA.X86
