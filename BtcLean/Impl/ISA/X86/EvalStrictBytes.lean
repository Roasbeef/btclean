import BtcLean.Impl.ISA.X86.EvalConsensusGate
import BtcLean.Impl.ISA.X86.EvalConsensusShift
import BtcLean.Impl.ISA.Core.ScriptRange

/-!
  # The measured signature in the x86-64 DER gate

  Every offset refers to the full vector with its trailing method byte.
  The range supplies a byte only after its position is proved in bounds.

  Checked claims:
  * Each scalar byte reads back as its unsigned natural value.
  * All later reads retain the original signature across local writes.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Strict

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Secp256k1
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {f : Flags} {r : Nat → Word}
  {base sp fs data stop : Word} {sig : List UInt8} {a b n : Nat} {s t : State}

/-- The independent predicate uses an unsigned byte at each offset. -/
def octet (sig : List UInt8) (i : Nat) : Nat := (sig.getD i 0).toNat

/-- A byte is smaller than 256 at every offset. -/
theorem small (sig : List UInt8) (i : Nat) : octet sig i < 256 :=
  (sig.getD i 0).toNat_lt

/-- The original contiguous bytes and their actual read permissions. -/
structure Bytes (p : Permissions) (m : Memory) (data : Word) (sig : List UInt8) : Prop where
  /-- Every represented byte is readable. -/
  access : UserSpan p.readable data sig.length
  /-- Each byte of the signature is at its original offset. -/
  source : ∀ i, ∀ hi : i < sig.length, m (data + word i) = sig[i].toBitVec

/-- A read within the checked span observes the model's corresponding byte. -/
theorem Bytes.atIndex (h : Bytes p m data sig) (i : Nat) (lt : i < sig.length) :
    UserSpan p.readable (data + word i) 1 ∧
    readLE m (data + word i) 1 = word (octet sig i) := by
  refine ⟨h.access.field i 1 (by omega), ?_⟩
  rw [Btcd.RiscV.readByte, h.source i lt]
  apply BitVec.eq_of_toNat_eq
  simp [word, octet, List.getD, lt]

/-- A separated write preserves the same measured signature and permissions. -/
theorem Bytes.after (h : Bytes p m data sig) {atPtr : Word} (v : Word)
    (away : DisjointRead atPtr n data sig.length) :
    Bytes p (storeLE n m atPtr v) data sig := by
  refine ⟨h.access, fun i hi => ?_⟩
  simp only [storeLE, ite_eq_right (Nat.not_lt.mpr (away i hi))]
  exact h.source i hi

/-- The three live caller registers remain unchanged through the check. -/
def Kept (r q : Nat → Word) : Prop := q 4 = r 4 ∧ q 5 = r 5 ∧ q 12 = r 12

/-- Consecutive checks preserve the original three registers. -/
theorem Kept.trans {q v : Nat → Word} (h : Kept r q) (g : Kept q v) : Kept r v :=
  ⟨g.1.trans h.1, g.2.1.trans h.2.1, g.2.2.trans h.2.2⟩

end BtcLean.Impl.ISA.X86.Eval.Strict
