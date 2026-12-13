import BtcLean.Impl.ISA.RV64.P2SH
import BtcLean.Impl.ISA.RV64.WitnessDecision

/-!
  # Nonmatching RV64 template inputs

  The fast path needs only the raw length. For longer scripts we
  preserve the prevector and original bytes across the verifier's
  temporary writes and both helper calls.

  Checked claims:
  * Unchanged input fields preserve both independent template tests.
  * The short case still requires only the size field.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {m heap : Memory} {r : Nat → Word}
  {base sp low guard obj : Word} {keep next : Word → Nat → Prop}

/-- A short raw size or a represented script for which neither
template matches. The caller specifies the regions it protects. -/
def Nonmatching (p : Permissions) (m : Memory) (obj : Word)
    (keep : Word → Nat → Prop) : Prop :=
  ShortSize (readLE m (obj + 28) 4) ∨
    ∃ data stop bytes, Storage m obj data bytes.length ∧ ScriptRange m data stop bytes ∧
      DataAccess p.readable obj 8 ∧ Span p.readable data bytes.length ∧
      keep obj 32 ∧ keep data bytes.length ∧
      BtcLean.Script.isPayToScriptHash bytes = false ∧ BtcLean.Script.witnessProgram? bytes = none

/-- If the size and each protected field survive, the new memory
supports the same negative template checks. -/
theorem Nonmatching.after (input : Nonmatching p m obj keep)
    (size : readLE heap (obj + 28) 4 = readLE m (obj + 28) 4)
    (preserve : ∀ a n, keep a n → next a n)
    (field : ∀ a n, keep a n → ∀ i k : Nat, i + k ≤ n →
      readLE heap (a + word i) k = readLE m (a + word i) k) :
    Nonmatching p heap obj next := by
  rcases input with short | ⟨data, stop, bytes, layout, view, ptr, span, old, script, no, miss⟩
  · exact .inl (size.symm ▸ short)
  refine .inr ⟨data, stop, bytes, ?_, view.after ?_, ptr, span,
    preserve _ _ old, preserve _ _ script, no, miss⟩
  · have address : readLE heap obj 8 = readLE m obj 8 := by
      simpa [word] using field _ _ old 0 8 (by decide)
    unfold Storage
    rw [size, address]
    exact layout
  · intro i hi
    have byte := field _ _ script i 1 (by omega)
    rw [readByte, readByte] at byte
    simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) byte

/-- Template inputs are disjoint from both the temporary program
initialization and the two call frames. -/
def Slots (low sp : Word) (keep : Word → Nat → Prop) (a : Word) (n : Nat) : Prop :=
  DisjointRead low 120 a n ∧ DisjointRead sp 128 a n ∧ keep a n

end BtcLean.Impl.ISA.RV64.Verify
