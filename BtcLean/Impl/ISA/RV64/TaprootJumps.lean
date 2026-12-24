import BtcLean.Impl.ISA.RV64.GoSlot
import BtcLean.Impl.ISA.RV64.TaprootEnv

/-!
  # The trampolines of the btcd BIP341 signature hash on RV64

  The linker reaches distant functions through trampolines of two
  instructions. Each one computes the address of the function in x31.

  Checked claims:
  * A trampoline changes no other register and no memory.
-/

namespace BtcLean.Impl.ISA.RV64.Taproot

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages

variable {p : Permissions} {I : Word → Prop} {start : Memory}

/-- The code at `source` jumps to `target`. -/
def Hops (p : Permissions) (I : Word → Prop) (start : Memory) (source target : Word) : Prop :=
  ∀ (m : Memory) (r : Nat → Word), (∀ x, I x → m x = start x) →
    CheckedArrives p ⟨source, r, m⟩ fun t =>
      t.pc = target ∧ (∀ k, k ≠ 31 → t.regs k = r k) ∧ t.mem = m

/-- A trampoline that decodes to a jump. -/
private theorem hop {base target : Word} {code : Array (BitVec 8)}
    (linked : Linked p I start (base, code))
    (run : ∀ (m : Memory) (r : Nat → Word), Text.Mapped base code m →
      CheckedArrives p ⟨base, r, m⟩ fun t => t.pc = target ∧ (∃ w, t.regs = put r 31 w) ∧
        t.mem = m) : Hops p I start base target := by
  intro m r same
  obtain ⟨t, path, pc, ⟨w, regs⟩, mem⟩ := run m r fun i hi =>
    (same _ (linked.2.1.2 i hi)).trans (linked.2.2 i hi)
  refine ⟨t, path, pc, fun k ne => ?_, mem⟩
  rw [regs, put_apply]
  split <;> rfl

/-- Run the two instructions of a linked trampoline. -/
local macro "hop_block " code:ident member:term : tactic =>
  `(tactic|
    (have linked := $code _ $member
     refine hop linked fun m r mapped => ?_
     have ex := linked.1
     dsimp only at mapped ex
     rv_block mapped
     exact ⟨_, .refl, by dsimp only; decide, ⟨_, rfl⟩, rfl⟩))

/-- The trampoline to WriteByte. -/
theorem hopByte (code : ∀ t ∈ texts, Linked p I start t) :
    Hops p I start btcdRV64BufferWriteByteTrampolineBase btcdRV64BufferWriteByteBase := by
  hop_block code (show (btcdRV64BufferWriteByteTrampolineBase,
    btcdRV64BufferWriteByteTrampoline) ∈ texts by simp [texts])

/-- The trampoline to the buffer's Write. -/
theorem hopWrite (code : ∀ t ∈ texts, Linked p I start t) :
    Hops p I start btcdRV64BufferWriteTrampolineBase btcdRV64BufferWriteBase := by
  hop_block code (show (btcdRV64BufferWriteTrampolineBase, btcdRV64BufferWriteTrampoline) ∈ texts by
    simp [texts])

/-- The trampoline to binary.Write. -/
theorem hopNumber (code : ∀ t ∈ texts, Linked p I start t) :
    Hops p I start btcdRV64BinaryWriteTrampolineBase btcdRV64BinaryWriteBase := by
  hop_block code (show (btcdRV64BinaryWriteTrampolineBase, btcdRV64BinaryWriteTrampoline) ∈ texts by
    simp [texts])

/-- The trampoline to the allocator. -/
theorem hopObject (code : ∀ t ∈ texts, Linked p I start t) :
    Hops p I start btcdRV64NewObjectTrampolineBase btcdRV64NewObjectBase := by
  hop_block code (show (btcdRV64NewObjectTrampolineBase, btcdRV64NewObjectTrampoline) ∈ texts by
    simp [texts])

/-- The trampoline to the digest's Reset. -/
theorem hopReset (code : ∀ t ∈ texts, Linked p I start t) :
    Hops p I start btcdRV64ShaResetTrampolineBase btcdRV64ShaResetBase := by
  hop_block code (show (btcdRV64ShaResetTrampolineBase, btcdRV64ShaResetTrampoline) ∈ texts by
    simp [texts])

/-- The trampoline to the type assertion. -/
theorem hopAssert (code : ∀ t ∈ texts, Linked p I start t) :
    Hops p I start btcdRV64TypeAssertTrampolineBase btcdRV64TypeAssertBase := by
  hop_block code (show (btcdRV64TypeAssertTrampolineBase, btcdRV64TypeAssertTrampoline) ∈ texts by
    simp [texts])

/-- The trampoline to the digest's Sum. -/
theorem hopSum (code : ∀ t ∈ texts, Linked p I start t) :
    Hops p I start btcdRV64ShaSumTrampolineBase btcdRV64ShaSumBase := by
  hop_block code (show (btcdRV64ShaSumTrampolineBase, btcdRV64ShaSumTrampoline) ∈ texts by
    simp [texts])

end BtcLean.Impl.ISA.RV64.Taproot
