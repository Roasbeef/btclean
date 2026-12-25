import BtcLean.Impl.ISA.Slices
import BtcLean.Impl.ISA.X86.CountTests
import BtcLean.Script.Interpreter.FindAndDelete

/-!
  # The invariant of Core's FindAndDelete

  The compiled scan compares bytes at the iterator with the pattern and
  copies the opcodes that it keeps.

  Checked claims:
  * Equal bytes in memory mean that the rest of the script starts with the
    pattern.
-/

namespace BtcLean.Impl.ISA

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (findAndDeleteFrom)
open X86 (Counts.add)

/-- The bytes kept so far, when the scan has read `q` bytes. -/
structure DeleteProgress (code pat out : List UInt8) (q found : Nat) : Prop where
  /-- The iterator is in the script. -/
  within : q ≤ code.length
  /-- The deletion of the rest completes the result. -/
  total : out ++ findAndDeleteFrom pat (code.drop q) = findAndDeleteFrom pat code
  /-- Without a match everything was kept. -/
  whole : found = 0 → out = code.take q
  /-- Each match has at least one byte. -/
  few : found ≤ q
  /-- Nothing is kept twice. -/
  short : out.length ≤ q

variable {m : Memory} {pdata ptr : Word} {q : Nat} {pat code : List UInt8}

/-- The compiled comparison decides the prefix test. -/
theorem prefix_test (pats : ShaReply.argument m pdata (word pat.length) = pat)
    (codes : ShaReply.argument m ptr (word code.length) = code)
    (fit : q + pat.length ≤ code.length) :
    pat.isPrefixOf (code.drop q) = true ↔
      ∀ i < pat.length, m (pdata + word i) = m (ptr + word q + word i) := by
  rw [List.isPrefixOf_iff_prefix, List.prefix_iff_getElem?]
  have each (i : Nat) (lt : i < pat.length) :
      (code.drop q)[i]? = some pat[i] ↔ m (pdata + word i) = m (ptr + word q + word i) := by
    rw [slice_byte pats lt, BitVec.add_assoc, Counts.add, slice_byte codes (by omega),
      List.getElem?_drop, List.getElem?_eq_getElem (by omega), Option.some.injEq, eq_comm]
    exact ⟨congrArg _, UInt8.toBitVec_inj.mp⟩
  exact ⟨fun all i lt => (each i lt).mp (all i lt), fun all i lt => (each i lt).mpr (all i lt)⟩

end BtcLean.Impl.ISA
