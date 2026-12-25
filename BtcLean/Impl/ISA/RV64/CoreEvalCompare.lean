import BtcLean.Impl.ISA.RV64.CoreCompareLibrary
import BtcLean.Impl.ISA.RV64.CoreEvalStorage

/-!
  # A call to memcmp from the body of EvalScript on RV64

  Checked claims:
  * `Stage.compare`: the result is zero exactly when both ranges have the
    same bytes. The state of the interpreter is the same.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m : Memory} {cell old out a b back : Word} {E : EvalCall}
  {mine temp : List (Word × Nat)} {k n j room cap : Nat} {last : List UInt8}
  {rows : List StackRow} {g : Nat → Word} {u : State} {post : State → Prop}

/-- memcmp from the body compares two ranges. -/
theorem Stage.compare (cover : lib.Covers (compareLibrary p))
    (fixed : EvalFixed p H lib S base start cell E)
    (h : Stage H S base start E mine k u.mem n old room last out cap rows temp)
    (call : Calling E.sp g m coreRV64MemcmpPLTBase back u)
    (even : back.toNat % 2 = 0) (short : j < 2 ^ 64) (left : u.regs 10 = a) (right : u.regs 11 = b)
    (count : u.regs 12 = word j) (read : Span p.readable a j ∧ Apart S (a, j))
    (read' : Span p.readable b j ∧ Apart S (b, j))
    (next : ∀ v, CallSite E.sp g back v →
      (v.regs 10 = 0 ↔
        ShaReply.argument u.mem a (word j) = ShaReply.argument u.mem b (word j)) →
      Changes (spots E.sp [(18446744073709547520#64, 4096)]) u.mem v.mem →
      Stage H S base start E mine k v.mem n old room last out cap rows temp →
      Served p lib post v) : Served p lib post u := by
  have value : (word j).toNat = j := X86.Counts.value short
  have low : u.regs 2 - 4096 = E.sp + 18446744073709547520#64 := by
    rw [call.top]
    exact callStack_eq E.sp
  have inner : Part (E.sp + 18446744073709547520#64, 4096) S :=
    fixed.frame.slot 18446744073709547520#64 4096 (by decide)
  have room' := fixed.frame.room fixed.ses
  have ready : (compareLibrary p).ready u := by
    refine ⟨call.pc, ⟨by rw [call.top]; exact fixed.frame.aligned, by rwa [call.link], ?_, ?_⟩,
      ?_, ?_, ?_, ?_⟩
    · rw [low]
      exact room'.span _ _ (by decide)
    · rw [low]
      exact room'.own _ _ (by decide)
    · rw [left, count, value]
      exact read.1
    · rw [right, count, value]
      exact read'.1
    · rw [CoreSha.Below, low, left, count, value]
      exact (read.2.mono inner).reads
    · rw [CoreSha.Below, low, right, count, value]
      exact (read'.2.mono inner).reads
  refine .cover cover ready fun v reply => ?_
  obtain ⟨back', keep, answer, wide⟩ := reply
  rw [low] at keep
  refine next v (call.returned back') ?_ keep 
    (h.changes (os := [(18446744073709547520#64, 4096)]) fixed keep (by decide) (by decide))
  have zero := Core.Memcmp.Result.zero answer
  rw [left, right, count] at zero
  refine Iff.trans ?_ zero
  constructor
  · intro eq
    rw [eq]
    rfl
  · intro eq
    rw [← wide, eq]
    rfl

end BtcLean.Impl.ISA.RV64.CoreEval
