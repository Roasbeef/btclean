import BtcLean.Impl.ISA.HeapScriptSnoc
import BtcLean.Impl.ISA.X86.CallSite
import BtcLean.Impl.ISA.X86.CheckSigLinked
import BtcLean.Impl.ISA.X86.CountTests
import BtcLean.Impl.ISA.X86.HeapCall
import BtcLean.Impl.ISA.X86.Slots
import BtcLean.Impl.ISA.X86.WalkTactic

/-!
  # The locals of FindAndDelete on x86-64

  The function keeps the pattern, the end of the script and the number of
  matches in registers. The iterator, the reference to the script and the
  new script object are locals.

  Checked claims:
  * The first insertion starts with an empty result and the iterator at
    the first byte of the script.
-/

namespace BtcLean.Impl.ISA.X86.CheckSig

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open StackBlock (spots)

set_option maxRecDepth 65536

/-- The linked address of FindAndDelete. -/
abbrev delete : Word := coreAMD64FindAndDeleteBase

variable {p : Permissions} {m : Memory} {r g : Nat → Word} {f : Flags}
  {sp fs script pattern back guard ptr pptr : Word} {n k cap pcap : Nat} {code pat : List UInt8}

/-- The words that the epilogue reads. -/
def deleteSaved (g : Nat → Word) (guard back : Word) : List (Word × Word) :=
  [(120, guard), (136, g 3), (144, g 5), (152, g 12), (160, g 13), (168, g 14), (176, g 15),
    (184, back)]

/-- The two references that every pass reloads. -/
def deleteArgs (sp script : Word) : List (Word × Word) := [(16, script), (24, sp + 80#64)]

/-- The registers that survive every pass. -/
structure DeleteLive (r : Nat → Word) (pattern last : Word) (found : Nat) : Prop where
  /-- R13: the number of matches. -/
  found : r 13 = word found
  /-- R14: the pattern object. -/
  pattern : r 14 = pattern
  /-- R15: the end of the script. -/
  last : r 15 = last

/-- The empty result and the iterator are set up. -/
theorem deleteStart (linked : Linked p m) (room : StackRoom p 4112 192 0 sp)
    (top : r 4 = sp) (one : r 7 = script) (two : r 6 = pattern)
    (access : UserSpan p.readable script 32)
    (gap : DisjointRead (sp - BitVec.ofNat 64 4112) 4304 script 32)
    (source : HeapScript m script ptr cap code) (ref : readLE m (sp + 16#64) 8 = script) :
    CheckedArrives p ⟨delete + 60, r, f, m, fs⟩ (fun t => t.pc = delete + 149 ∧ t.fsBase = fs ∧
      t.regs 4 = sp ∧ DeleteLive t.regs pattern (ptr + word code.length) 0 ∧ t.regs 3 = ptr ∧
      t.regs 6 = word 0 ∧ Changes (spots sp [(8, 4), (24, 8), (72, 40)]) m t.mem ∧
      readLE t.mem (sp + 8#64) 4 = word 0 ∧ readLE t.mem (sp + 72#64) 8 = ptr ∧
      readLE t.mem (sp + 108#64) 4 = word 0 ∧ readLE t.mem (sp + 24#64) 8 = sp + 80#64) := by
  have ex := (linked .delete).2
  replace linked := (linked .delete).1
  simp only [Code.base, Code.image] at linked ex
  have a28 : UserSpan p.readable (script + 28#64) 4 := access.field 28 4 (by decide)
  have a0 : UserSpan p.readable script 8 := by simpa using access.field 0 8 (by decide)
  have g28 := gap.field 28 4 (by decide)
  have g0 : DisjointRead (sp - BitVec.ofNat 64 4112) 4304 script 8 :=
    fun i lt => gap i (by omega)
  have short := source.short
  have low := Counts.low (n := code.length) (by omega)
  have none : (decide (BitVec.toNat 0#64 < (28#64).toNat) || (0#64 : Word) == 28#64) = true := by
    decide
  have low0 : BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) = 0#64 := by decide
  rcases source.form with ⟨short, rfl, rfl, field⟩ | ⟨-, block⟩
  · have value := Counts.value (n := code.length) (by omega)
    have direct := Counts.inline (n := code.length) (by omega)
    x86_steps 8 linked ex room [top, one, two, field, ref, StackReads.foreign g28,
      StackReads.foreignTop g28, low, low0, none, value, direct, short, Counts.low28, decide_true,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte] 149
    refine ⟨by dsimp only; decide, _, .refl, rfl, rfl, ?_, ⟨rfl, rfl, ?_⟩, rfl, rfl, ?_, ?_, ?_,
      ?_, ?_⟩
    · simp [put_apply, top]
    · simp [put_apply]
    · spot_changes
    · x86_norm [low0, word]
    · x86_norm [word]
    · x86_norm [word]
      exact StackReads.cleared _ sp 104#64
    · x86_norm [word]
  · obtain ⟨field, ptr, -, -, -⟩ := block
    have low29 := Counts.low (n := code.length + 29) (by omega)
    have value := Counts.value (n := code.length + 29) (by omega)
    have direct := Counts.inline (n := code.length + 29) (by omega)
    have signed := Counts.signed (n := code.length) (by omega)
    x86_steps 7 linked ex room [top, one, two, field, ptr, ref, StackReads.foreign g28,
      StackReads.foreignTop g28, StackReads.foreign g0, StackReads.foreignTop g0, low, low0, none,
      low29, value, direct, signed, Counts.biased, Counts.unbias, Counts.low28, Bool.not_false,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte] 149
    refine ⟨by dsimp only; decide, _, .refl, rfl, rfl, ?_, ⟨rfl, rfl, ?_⟩, rfl, rfl, ?_, ?_, ?_,
      ?_, ?_⟩
    · simp [put_apply, top]
    · simp [put_apply, BitVec.add_comm]
    · spot_changes
    · x86_norm [low0, word]
    · x86_norm [word]
    · x86_norm [word]
      exact StackReads.cleared _ sp 104#64
    · x86_norm [word]

end BtcLean.Impl.ISA.X86.CheckSig
