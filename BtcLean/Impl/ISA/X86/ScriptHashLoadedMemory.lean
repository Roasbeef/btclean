import BtcLean.Impl.ISA.Ranges
import BtcLean.Impl.ISA.X86.CheckSigLinked
import BtcLean.Impl.ISA.X86.InterpreterLinked
import BtcLean.Impl.ISA.X86.SecpMapped
import BtcLean.Impl.ISA.X86.ScriptHashLoadedPush
import BtcLean.Impl.ISA.X86.VerifyUnlockFlagLoader

/-!
  # One concrete memory for P2SH on x86-64

  The theorems on P2SH take the caller's memory as a set of conditions. This
  module uses the loader of the P2PKH proofs as one such memory. It holds the
  transaction, both scripts, the checker and all linked code.

  Checked claims:
  * The stack and the status word lie in a range that has none of the other
    objects.
  * All functions, the constants and the static values of Bitcoin Core are
    at their linked addresses.
-/

namespace BtcLean.Impl.ISA.X86.ScriptHash.Loaded

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment separate)
open BtcLean.Impl.ISA.Tokenizer (word)
open Verify.SequencePool (permissions parts imageIndex ordered)
open Verify.SequencePool.KeyHash (flagMemory)

set_option maxRecDepth 65536

variable {H : Heap (Data permissions)} {m : Memory} {empty : Bool} {sig pk : List UInt8}
  {a v : Word} {n j : Nat} {code : Array (BitVec 8)}

/-- The stack of the call, the return address and the status word. -/
def stack : Word × Nat := (0x17140, 0x10fc4)

/-- The caller's own memory is in use. -/
def Reserved (H : Heap (Data permissions)) (m : Memory) : Prop :=
  ∀ x : Word, x.toNat < 0x4500000 → H.taken m x

/-- So is each range of it. -/
theorem Reserved.owned (held : Reserved H m) (fit : a.toNat + n ≤ 0x4500000) :
    H.Owned m a n := fun i lt => held _ (by
  rw [word, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega)

/-- A range below or above the stack is apart from it. -/
theorem apart (side : a.toNat + n ≤ 0x17140 ∨ 0x28104 ≤ a.toNat) (fit : a.toNat + n ≤ 2 ^ 64) :
    Apart stack (a, n) :=
  .of_reads (separate (by decide) fit side.symm)

/-- A listed word of the loader has its value. -/
theorem field (small : pk.length ≤ 10000) (listed : (parts pk)[j]? = some (.field a v))
    (gap : a.toNat + 8 ≤ 2 ^ 64 ∧ (a.toNat + 8 ≤ 0x2000 ∨ 0x3000 ≤ a.toNat)) :
    readLE (flagMemory m empty sig pk) a 8 = v :=
  Core.Legacy.Loader.readField (ordered small) listed (Core.SplitScript.apart gap)

/-- A listed image of the loader is mapped. -/
theorem image (small : pk.length ≤ 10000) (listed : (parts pk)[j]? = some (.image a code))
    (gap : a.toNat + code.size ≤ 2 ^ 64 ∧ (a.toNat + code.size ≤ 0x2000 ∨ 0x3000 ≤ a.toNat)) :
    Mapped a code (flagMemory m empty sig pk) :=
  Core.Legacy.Loader.mapped (ordered small) listed (Core.SplitScript.apart gap)

/-- The first byte of a word with a small value. -/
theorem firstByte (whole : readLE m a 8 = 1) : readLE m a 1 = 1 := by
  have byte := congrArg (BitVec.truncate 8) whole
  simp only [readLE] at byte ⊢
  bv_decide

/-- The functions of the interpreter are mapped. The caller's memory holds
the two that the table does not list. -/
theorem interpreter (small : pk.length ≤ 10000) :
    Interpreter.Linked permissions (flagMemory (pushed m) empty sig pk) := fun k => by
  refine ⟨?_, ?_⟩
  · by_cases other : k ≠ .pushOnly ∧ k ≠ .pushOnlyFrom
    · have listed : (parts pk)[imageIndex k.base]? = some (.image k.base k.image) := by
        cases k <;> first | rfl | exact absurd rfl other.1 | exact absurd rfl other.2
      refine image small listed ?_
      cases k <;> decide +kernel
    · obtain rfl | rfl : k = .pushOnly ∨ k = .pushOnlyFrom := by tauto
      · exact (pushed_code small).1
      · exact (pushed_code small).2
  · cases k <;> exact Verify.SequencePool.executable (by decide +kernel) (by decide +kernel)

/-- So are the functions of the signature check. -/
theorem helper (small : pk.length ≤ 10000) :
    CheckSig.Linked permissions (flagMemory m empty sig pk) := fun k => by
  have listed : (parts pk)[imageIndex k.base]? = some (.image k.base k.image) := by
    cases k <;> rfl
  refine ⟨image small listed ?_, ?_⟩
  · cases k <;> decide +kernel
  · cases k <;> exact Verify.SequencePool.executable (by decide +kernel) (by decide +kernel)

/-- So are the curve functions and their context. -/
theorem curve (small : pk.length ≤ 10000) :
    SecpMapped permissions (flagMemory m empty sig pk) where
  code k := by
    have listed : (parts pk)[imageIndex k.base]? = some (.image k.base k.image) := by
      cases k <;> rfl
    refine ⟨image small listed ?_, ?_⟩
    · cases k <;> decide +kernel
    · cases k <;> exact Verify.SequencePool.executable (by decide +kernel) (by decide +kernel)
  slot := field (j := imageIndex coreAMD64SecpContextSlotBase) small rfl (by decide)
  slotRead := Verify.SequencePool.readable (by decide)
  context := image (j := imageIndex coreAMD64SecpContextBase) small rfl (by decide +kernel)
  contextRead := Verify.SequencePool.readable (by decide +kernel)

end BtcLean.Impl.ISA.X86.ScriptHash.Loaded
