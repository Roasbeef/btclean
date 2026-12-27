import BtcLean.Impl.ISA.RV64.MethodTactic

/-!
  # Trampolines of the Go linker on RV64

  A jal instruction reaches one mebibyte. For a function that is farther away
  the linker adds a trampoline, which loads the address to register 31 and
  jumps. A call goes through the trampoline to the entry of the function.

  Checked claims:
  * A run through a trampoline continues at the function with the same memory
    and the same registers, apart from register 31.
-/

namespace BtcLean.Impl.ISA.RV64

open BtcLean.Impl.Btcd.RiscV (Word Memory State put)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)

/-- The code `t` continues at `goal`. It writes only register 31. -/
def Stub (t : Word × Array (BitVec 8)) (goal : Word) : Prop :=
  ∀ (p : Permissions) (r : Nat → Word) (m : Memory), TextAccess p t.1 t.2.size →
    Mapped t.1 t.2 m → CheckedArrives p ⟨t.1, r, m⟩ fun u =>
      u.pc = goal ∧ u.mem = m ∧ ∀ i, i ≠ 31 → u.regs i = r i

variable {p : Permissions} {H : GoHeap} {a : StackArea} {g goal : Word} {I : Word → Prop}
  {start m : Memory} {r : Nat → Word} {t : Word × Array (BitVec 8)} {post : State → Prop}

/-- A run continues at the function. -/
theorem Stub.hop (stub : Stub t goal) (code : Linked p I start t) (f : GoFrame p H a g I start m)
    (next : ∀ x, CheckedArrives p ⟨goal, put r 31 x, m⟩ post) :
    CheckedArrives p ⟨t.1, r, m⟩ post := by
  obtain ⟨⟨pc, regs, mem⟩, path, rfl, rfl, same⟩ := stub p r m code.1 (code.now f)
  obtain ⟨v, more, done⟩ := next (regs 31)
  have eq : regs = put r 31 (regs 31) := by
    funext i
    by_cases one : i = 31
    · simp [put, one]
    rw [show regs i = r i from same i one]
    simp [put, one]
  dsimp only at path more
  rw [← eq] at more
  exact ⟨v, path.trans more, done⟩

/-- `stub_run` proves that a linked trampoline is a `Stub`. -/
macro (name := stubRun) "stub_run" : tactic =>
  `(tactic| (
    intro p r m ex text
    dsimp only at ex text ⊢
    rv_block text
    exact ⟨_, .refl, rfl, rfl, fun i ne => by simp [put, ne]⟩))

end BtcLean.Impl.ISA.RV64
