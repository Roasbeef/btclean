import BtcLean.Impl.ISA.X86.VerifyCopyNumberSaved

/-!
  # Live x86-64 verifier fields after a deep copy

  The allocations for both stacks remain outside the verifier
  frame. Initializing the second execution data object can change
  neither element header nor any payload byte.

  Checked claims:
  * The copy preserves the caller slots outside its spills and
    saved vector, and live reads outside the frame.
  * A one-byte copy of the serialized number represents the same
    Script number after the second call's setup writes.
-/

namespace BtcLean.Impl.ISA.X86.Verify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {live : Word → Prop} {sp base buf src dst ptr : Word} {n : Nat}
  {t u : State} {m heap out : Memory}

/-- The original and saved stacks contain the same encoded number. -/
def SavedNumber (sp buf src dst ptr : Word) (n : Nat) (m : Memory) : Prop :=
  Output.Header m (sp + 1984) src (src + 24) (src + 24) ∧
    Output.Header m (sp + 2016) dst (dst + 24) (dst + 24) ∧
    Output.Holds m src buf (buf + 1) (Script.ScriptNum.encode n) ∧
    Output.Holds m dst ptr (ptr + 1) (Script.ScriptNum.encode n)

/-- Each read above the copy spills and outside the saved stack
header retains its value from the first interpreter return. -/
theorem Copied.slot (copy : Copied live base sp buf src dst ptr t u)
    (frame : Span live sp 2640) (off : Word) (k : Nat)
    (lo : 1920 ≤ off.toNat) (hi : off.toNat + k ≤ 2632)
    (gap : off.toNat + k ≤ 2016 ∨ 2040 ≤ off.toNat) :
    readLE u.mem (sp + off) k = readLE t.mem (sp + off) k := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, keep⟩ := copy
  apply keep
  · simpa using frame.field off.toNat k (by omega)
  · intro i bound
    rw [BitVec.add_assoc, BitVec.add_comm sp, BitVec.add_sub_cancel,
      BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  · apply DisjointRead.atOffsets
    intro i
    rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    change 24 ≤ (2 ^ 64 - 2016 + (off.toNat + i.val % 2 ^ 64) % 2 ^ 64) % 2 ^ 64
    omega

/-- All live reads outside the verifier frame survive the copy. -/
theorem Copied.preserved (copy : Copied live base sp buf src dst ptr t u) :
    Heap.Preserved live sp 2632 t.mem u.mem := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, keep⟩ := copy
  exact fun a k span safe => keep a k span (stackPrefix safe (by decide))
    (safe.storeField 2016 24 (by decide))

/-- The linked setup preserves either one-byte representation of
the positive number outside its local stores. -/
theorem savedPayload (writes : Framed heap out sp 2568)
    (item : Output.Holds m src buf (buf + 1) (Script.ScriptNum.encode n))
    (pos : 0 < n) (bound : n ≤ 16)
    (header : Output.Header heap dst ptr (ptr + 1) (ptr + 1)) (copy : heap ptr = m buf)
    (vec : DisjointRead sp 2632 dst 24) (byte : DisjointRead sp 2632 ptr 1) :
    Output.Holds out dst ptr (ptr + 1) (Script.ScriptNum.encode n) := by
  have len : (Script.ScriptNum.encode n).length = 1 := by
    interval_cases n <;> decide +kernel
  refine ⟨?_, ?_⟩
  · rw [len]
    exact VectorFrame.header writes (stackPrefix vec (by decide)) header
  · intro i hi
    have zero : i = 0 := by omega
    subst i
    have same := writes.byte (stackPrefix byte (by decide)) (i := 0) (by decide)
    have old := item.2 0 hi
    simp only [word, BitVec.add_zero] at same old ⊢
    exact same.trans (copy.trans old)

end BtcLean.Impl.ISA.X86.Verify
