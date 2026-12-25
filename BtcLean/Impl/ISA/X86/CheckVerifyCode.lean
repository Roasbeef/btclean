import BtcLean.Impl.ISA.FramePuts
import BtcLean.Impl.ISA.MultisigImages
import BtcLean.Impl.ISA.SpendImages
import BtcLean.Impl.ISA.StackImages
import BtcLean.Impl.ISA.X86.ExecuteEntry
import BtcLean.Impl.ISA.X86.WalkTactic

/-!
  # The code of btcd's OP_CHECKSIGVERIFY and OP_CHECKMULTISIGVERIFY on x86-64

  Both functions have the same code. They call the check, return its error if
  it has one, and otherwise call abstractVerify with an error code of their own.
  They differ in the address of the check and in that code.

  The word at `b` is the return address of the two calls. The frame of the
  function follows, and its own return address is 56 bytes higher.

  Checked claims:
  * Each of the two functions has the four blocks that the shared proof needs.
-/

namespace BtcLean.Impl.ISA.X86.CheckVerify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Segwit (puts)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

/-- The function at `base` opens its frame, saves the opcode record and the
engine, and calls `inner` with its own arguments. -/
def Opens (base inner : Word) (code : Array (BitVec 8)) : Prop :=
  ∀ (p : Permissions) (r : Nat → Word) (f : Flags) (m : Memory) (fs b : Word),
    Mapped base code m → UserSpan p.executable base code.size → r 4 = b + 56 →
    UserSpan p.readable (r 14 + 16) 8 → (readLE m (r 14 + 16) 8).toNat < (b + 56).toNat →
    UserSpan p.writable b 104 → CheckedArrives p ⟨base, r, f, m, fs⟩ fun t =>
      t.pc = inner ∧ t.regs 4 = b ∧ (∀ k, k ≠ 4 → k ≠ 5 → t.regs k = r k) ∧
        t.mem = storeLE 8 (puts m b [(48, 8, r 5), (72, 8, r 3), (64, 8, r 0), (96, 8, r 6)]) b
          (base + 37)

/-- The function removes its frame and returns to its caller. -/
def Leaves (r : Nat → Word) (m : Memory) (b : Word) (t : State) : Prop :=
  t.pc = readLE m (b + 56) 8 ∧ t.regs 4 = b + 64 ∧ (∀ k, k ≠ 4 → k ≠ 5 → t.regs k = r k) ∧
    t.mem = m

/-- After the check, an error goes to the caller. -/
def Stops (base : Word) (code : Array (BitVec 8)) : Prop :=
  ∀ (p : Permissions) (r : Nat → Word) (f : Flags) (m : Memory) (fs b : Word),
    Mapped base code m → UserSpan p.executable base code.size → r 4 = b + 8 →
    UserSpan p.readable b 104 → (readLE m (b + 56) 8).toNat < 2 ^ 47 → r 0 ≠ 0 →
    CheckedArrives p ⟨base + 37, r, f, m, fs⟩ (Leaves r m b)

/-- After the check without an error, the function calls abstractVerify with
the saved record, the saved engine and the error code `no`. -/
def Asks (base : Word) (code : Array (BitVec 8)) (no : Word) : Prop :=
  ∀ (p : Permissions) (r : Nat → Word) (f : Flags) (m : Memory) (fs b : Word),
    Mapped base code m → UserSpan p.executable base code.size → r 4 = b + 8 →
    UserSpan p.readable b 104 → UserSpan p.writable b 104 → r 0 = 0 →
    CheckedArrives p ⟨base + 37, r, f, m, fs⟩ fun t =>
      t.pc = btcdAMD64AbstractVerifyBase ∧ t.regs 4 = b ∧ t.regs 0 = readLE m (b + 64) 8 ∧
        t.regs 3 = readLE m (b + 96) 8 ∧ t.regs 1 = no ∧
        (∀ k, k ≠ 0 → k ≠ 1 → k ≠ 3 → k ≠ 4 → t.regs k = r k) ∧
        t.mem = storeLE 8 m b (base + 62)

/-- The function returns the result of abstractVerify. -/
def Closes (base : Word) (code : Array (BitVec 8)) : Prop :=
  ∀ (p : Permissions) (r : Nat → Word) (f : Flags) (m : Memory) (fs b : Word),
    Mapped base code m → UserSpan p.executable base code.size → r 4 = b + 8 →
    UserSpan p.readable b 104 → (readLE m (b + 56) 8).toNat < 2 ^ 47 →
    CheckedArrives p ⟨base + 62, r, f, m, fs⟩ (Leaves r m b)

/-- The whole function: a check at `inner` and abstractVerify with the error
code `no`. -/
def Wraps (base inner : Word) (code : Array (BitVec 8)) (no : Word) : Prop :=
  Opens base inner code ∧ Stops base code ∧ Asks base code no ∧ Closes base code ∧
    (base + 37).toNat < 2 ^ 47 ∧ (base + 62).toNat < 2 ^ 47

/-- Decode one of the two functions. -/
macro "xWrapper" : tactic => `(tactic| (
  refine ⟨?_, ?_, ?_, ?_, by decide, by decide⟩
  · intro p r f m fs b code ex stack guard room write
    x86_block code
    x86_norm [stack]
    refine ⟨guard, ?_⟩
    erw [ite_eq_right (Execute.above room)]
    x86_block code
    x86_norm [stack]
    refine store_next code ex (write.field 48 8 (by decide)) fun code => ?_
    x86_block code
    x86_norm [stack]
    refine store_next code ex (write.field 72 8 (by decide)) fun code => ?_
    x86_block code
    x86_norm [stack]
    refine store_next code ex (write.field 64 8 (by decide)) fun code => ?_
    x86_block code
    x86_norm [stack]
    refine store_next code ex (write.field 96 8 (by decide)) fun code => ?_
    x86_block code
    x86_norm [stack]
    refine ⟨by simpa using write.field 0 8 (by decide), by dsimp only; decide, _, .refl,
      by dsimp only; decide, ?_, fun k four five => ?_, rfl⟩
    · simp only [put_apply, ↓reduceIte]
    · simp only [put_apply, four, five, ↓reduceIte]
  · intro p r f m fs b code ex stack read link bad
    x86_block code
    rw [ite_eq_left (by simpa using bad)]
    x86_block code
    x86_norm [stack]
    refine ⟨read.field 48 8 (by decide), read.field 56 8 (by decide), link, rfl, ?_,
      fun k four five => ?_, rfl⟩
    · simp only [put_apply, ↓reduceIte]
      rfl
    · simp only [put_apply, four, five, ↓reduceIte]
  · intro p r f m fs b code ex stack read write fine
    x86_block code
    rw [ite_eq_right (by simp [fine])]
    x86_block code
    x86_norm [stack]
    refine ⟨read.field 64 8 (by decide), read.field 96 8 (by decide),
      by simpa using write.field 0 8 (by decide), by dsimp only; decide, _, .refl,
      by dsimp only; decide, ?_, ?_, ?_, ?_, fun k zero one three four => ?_, rfl⟩
    · simp only [put_apply, ↓reduceIte]
    · simp only [put_apply, ↓reduceIte, Nat.reduceEqDiff]
    · simp only [put_apply, ↓reduceIte, Nat.reduceEqDiff]
    · simp only [put_apply, ↓reduceIte, Nat.reduceEqDiff]
      rfl
    · simp only [put_apply, zero, one, three, four, ↓reduceIte]
  · intro p r f m fs b code ex stack read link
    x86_block code
    x86_norm [stack]
    refine ⟨read.field 48 8 (by decide), read.field 56 8 (by decide), link, rfl, ?_,
      fun k four five => ?_, rfl⟩
    · simp only [put_apply, ↓reduceIte]
      rfl
    · simp only [put_apply, four, five, ↓reduceIte]))

/-- OP_CHECKSIGVERIFY. -/
theorem checkSig_wraps : Wraps btcdAMD64OpCheckSigVerifyBase btcdAMD64OpcodeCheckSigBase
    btcdAMD64OpCheckSigVerify 23 := by
  xWrapper

/-- OP_CHECKMULTISIGVERIFY. -/
theorem checkMultiSig_wraps : Wraps btcdAMD64OpCheckMultiSigVerifyBase
    btcdAMD64OpCheckMultiSigBase btcdAMD64OpCheckMultiSigVerify 24 := by
  xWrapper

end BtcLean.Impl.ISA.X86.CheckVerify
