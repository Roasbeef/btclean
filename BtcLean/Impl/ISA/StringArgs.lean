import BtcLean.Impl.ISA.Names
import BtcLean.Impl.ISA.RV64.Concat
import BtcLean.Impl.ISA.X86.Concat

/-!
  # The four strings at runtime.concatstring4

  Each architecture uses a different sequence of argument registers.
  The runtime needs readable strings and an aggregate size that fits
  a signed Go int. It receives a nil temporary buffer.

  Checked claims:
  * Every malformed-push branch supplies four nonempty readable strings
    with a combined length of 59 to 79 bytes on both architectures,
    given the pinned name ranges and a readable data segment.
-/

namespace BtcLean.Impl.ISA

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.TokenizerImages

namespace Tokenizer

/-- The length of the string formed by concatenating these Go strings. -/
def messageSize (parts : List (Word × Word)) : Nat :=
  (parts.map fun s => s.2.toNat).sum

/-- Every input string is nonempty and readable without wrapping. The
sum of their lengths fits a signed Go int. -/
def ConcatInput (readable : Word → Prop) (parts : List (Word × Word)) : Prop :=
  (∀ p ∈ parts, 0 < p.2.toNat ∧ RV64.Span readable p.1 p.2.toNat) ∧
  59 ≤ messageSize parts ∧ messageSize parts ≤ 79

private theorem inputs {segment : Nat × Nat} {readable : Word → Prop}
    {a b c d n k : Word} (perm : Permitted readable segment)
    (start : InData segment a 7)
    (name : InData segment b n ∧ 4 ≤ n.toNat ∧ n.toNat ≤ 22)
    (body : InData segment c k) (width : k = 35 ∨ k = 37)
    (suffix : InData segment d 13) :
    ConcatInput readable [(a, 7), (b, n), (c, k), (d, 13)] := by
  constructor
  · intro p h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact ⟨start.2.1, start.span perm⟩
    · exact ⟨name.1.2.1, name.1.span perm⟩
    · exact ⟨body.2.1, body.span perm⟩
    · exact ⟨suffix.2.1, suffix.span perm⟩
  · obtain ⟨_, low, high⟩ := name
    rcases width with rfl | rfl <;> simp [messageSize] <;> omega

end Tokenizer

open Tokenizer

namespace RV64.Next

/-- Pointer and length pairs after the nil buffer argument in Go ABIInternal. -/
def strings (r : Nat → Word) : List (Word × Word) :=
  [(r 11, r 12), (r 13, r 14), (r 15, r 16), (r 17, r 8)]

/-- The arguments of each RV64 call permit all four reads and a bounded sum. -/
theorem ConcatArgs.input {m : Btcd.RiscV.Memory} {sp g : Word} {op : UInt8}
    {why : PushFailure} {r : Nat → Word} {readable : Word → Prop}
    (args : ConcatArgs m sp g op why r) (names : Names m btcdRV64OpcodesBase rvData)
    (perm : Permitted readable rvData) :
    r 10 = 0 ∧ ConcatInput readable (strings r) := by
  obtain ⟨_, _, _, buf, a, al, b, bl, c, cl, d, dl⟩ := args
  refine ⟨buf, ?_⟩
  rw [strings, a, al, b, bl, c, cl, d, dl]
  refine inputs perm (by unfold InData; decide) (names op) ?_ ?_ (by unfold InData; decide)
  · cases why <;> unfold InData <;> decide
  · cases why <;> decide

end RV64.Next

namespace X86.Next

/-- Pointer and length pairs after the nil buffer argument in Go ABIInternal. -/
def strings (r : Nat → Word) : List (Word × Word) :=
  [(r 3, r 1), (r 7, r 6), (r 8, r 9), (r 10, r 11)]

/-- The arguments of each x86-64 call permit all four reads and a bounded sum. -/
theorem ConcatArgs.input {m : Btcd.RiscV.Memory} {sp bp g lo hi : Word} {op : UInt8}
    {why : PushFailure} {r : Nat → Word} {readable : Word → Prop}
    (args : ConcatArgs m sp bp g lo hi op why r)
    (names : Names m btcdAMD64OpcodesBase amdData)
    (perm : Permitted readable amdData) :
    r 0 = 0 ∧ ConcatInput readable (strings r) := by
  obtain ⟨_, _, _, _, _, buf, a, al, b, bl, c, cl, d, dl⟩ := args
  refine ⟨buf, ?_⟩
  rw [strings, a, al, b, bl, c, cl, d, dl]
  refine inputs perm (by unfold InData; decide) (names op) ?_ ?_ (by unfold InData; decide)
  · cases why <;> unfold InData <;> decide
  · cases why <;> decide

end X86.Next

end BtcLean.Impl.ISA
