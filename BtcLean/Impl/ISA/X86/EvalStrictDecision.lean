import BtcLean.Impl.ISA.X86.EvalStrictLeft
import BtcLean.Impl.ISA.X86.EvalStrictRight
import BtcLean.Impl.ISA.X86.EvalStrictReturn

/-!
  # The x86-64 DER decision at the common epilogue

  Each branch leaves the signature and stack unchanged before
  the common check of the saved thread guard.

  Checked claims:
  * A failing branch forces zero and a passing branch carries the next result.
  * The grouped tests agree with the independent BIP66 test including its final byte.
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

/-- A checked DER branch reaches the common epilogue with the
specified zero or one and the original caller registers. -/
def Decision (p : Permissions) (base : Word) (s : State) (ok : Bool) : Prop :=
  ∃ t, CheckedTrace p s t ∧ t.pc = base + 33 ∧ t.mem = s.mem ∧ t.fsBase = s.fsBase ∧
    Kept s.regs t.regs ∧ t.regs 2 = if ok then 1 else 0

/-- A failed check reaches the epilogue immediately. A successful
check continues from the reached state and keeps the final result. -/
theorem Decision.step {cond : Prop} [Decidable cond] {pc : Word} {next : Bool}
    (trace : CheckedTrace p s t) (dest : t.pc = base + if cond then pc else 33)
    (mem : t.mem = s.mem) (thread : t.fsBase = s.fsBase) (keep : Kept s.regs t.regs)
    (zero : t.regs 2 = 0) (path : cond → t.pc = base + pc → Decision p base t next) :
    Decision p base s (decide cond && next) := by
  by_cases yes : cond
  · rw [ite_eq_left yes] at dest
    obtain ⟨u, toExit, atExit, same, saved, kept, bit⟩ := path yes dest
    exact ⟨u, trace.trans toExit, atExit, same.trans mem, saved.trans thread, keep.trans kept,
      by simpa [yes] using bit⟩
  rw [ite_eq_right yes] at dest
  exact ⟨t, trace, dest, mem, thread, keep, by simpa [yes] using zero⟩

/-- The two nonempty fields have the measured tags, signs and padding. -/
def integers (sig : List UInt8) (a b : Nat) : Bool :=
  decide (octet sig 2 = 2 ∧ a ≠ 0) &&
    (decide (octet sig 4 < 128 ∧ ¬(a > 1 ∧ octet sig 4 = 0 ∧ octet sig 5 < 128)) &&
      (decide (octet sig (a + 4) = 2 ∧ b ≠ 0) &&
        decide (octet sig (a + 6) < 128 ∧
          ¬(b > 1 ∧ octet sig (a + 6) = 0 ∧ octet sig (a + 7) < 128))))

/-- The outer header fits the actual push size and the two fields
fill the entire DER body before the method byte. -/
def contents (sig : List UInt8) : Bool :=
  let x := octet sig 3
  let y := octet sig (5 + x)
  decide (octet sig 0 = 48 ∧ octet sig 1 = sig.length - 3) &&
    (decide (5 + x < sig.length ∧ x + y + 7 = sig.length) && integers sig x y)

/-- Grouping the length, tag and sign tests follows the literal
signature encoding check on the whole push, including the method. -/
theorem encoding (sig : List UInt8) :
    Der.isValidSignatureEncoding sig =
      (decide (9 ≤ sig.length ∧ sig.length ≤ 73) && contents sig) := by
  apply Bool.eq_iff_iff.mpr
  simp [Der.isValidSignatureEncoding, contents, integers, octet, and_assoc]

end BtcLean.Impl.ISA.X86.Eval.Strict
