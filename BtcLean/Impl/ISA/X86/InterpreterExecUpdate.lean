import BtcLean.Impl.ISA.RangeOffsets
import BtcLean.Impl.ISA.X86.InterpreterExecHeld

/-!
  # New values in the execution data of a tapscript on x86-64

  OP_CODESEPARATOR stores its position. A signature opcode lowers the
  budget, and the first check of a SINGLE signature stores the hash of the
  signed output. After such a step the execution data agrees with the new
  state of the reference.

  Checked claims:
  * `ExecHeld.update`: this holds for every step that writes only these three
    fields, if their new values are right.
  * `ExecHeld.stores`: the same for a bounded list of changes.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (ExecState)
open BtcLean.Script.Interpreter (codeSeparatorPosition)

variable {start m heap : Memory} {exec : Word} {rs : List (Word × Nat)}
  {single : Option (List UInt8)} {s s' : ExecState}

/-- A step that writes at most the separator, the budget and the hash of the
signed output leads to the state `s'` if the new values are those of `s'`. -/
theorem ExecHeld.update (h : ExecHeld start m exec single s)
    (same : ∀ x, Hits (exec, 121) x → ¬Hits (exec + 36#64, 4) x → ¬Hits (exec + 80#64, 41) x →
      heap x = m x)
    (separator : readLE heap (exec + 36#64) 4 = word (codeSeparatorPosition s').toNat)
    (budget : readLE heap (exec + 80#64) 8 = BitVec.ofInt 64 s'.validationWeight)
    (filled : ∀ hash, single = some hash → readLE heap (exec + 120#64) 1 = 0 ∨
      readLE heap (exec + 120#64) 1 = 1 ∧ ShaReply.argument heap (exec + 88#64) 32#64 = hash) :
    ExecHeld start heap exec single s' := by
  have part (o : Word) (n : Nat) (fit : o.toNat + n ≤ 121) (one : SlotsApart (o, n) (36#64, 4))
      (two : SlotsApart (o, n) (80#64, 41)) :
      ∀ x, Hits (exec + o, n) x → heap x = m x := fun x hit =>
    same x (Part.at_ (s := (exec, 121)) o n fit x hit) (one.spots x hit) (two.spots x hit)
  refine ⟨(sameRead (part 33#64 1 (by decide) (by decide) (by decide))).trans h.ready, separator,
    budget, filled, fun z mem x hit => ?_⟩
  have fit : ∀ z ∈ execStill, z.1.toNat + z.2 ≤ 121 ∧ SlotsApart z (36#64, 4) ∧
      SlotsApart z (80#64, 41) := by decide
  obtain ⟨fits, one, two⟩ := fit z mem
  exact (part z.1 z.2 fits one two x hit).trans (h.still z mem x hit)

/-- The same for stores inside of listed ranges. -/
theorem ExecHeld.stores (h : ExecHeld start m exec single s) (keep : Changes rs m heap)
    (gap : ∀ r ∈ rs, Apart r (exec, 121) ∨ Part r (exec + 36#64, 4) ∨ Part r (exec + 80#64, 41))
    (separator : readLE heap (exec + 36#64) 4 = word (codeSeparatorPosition s').toNat)
    (budget : readLE heap (exec + 80#64) 8 = BitVec.ofInt 64 s'.validationWeight)
    (filled : ∀ hash, single = some hash → readLE heap (exec + 120#64) 1 = 0 ∨
      readLE heap (exec + 120#64) 1 = 1 ∧ ShaReply.argument heap (exec + 88#64) 32#64 = hash) :
    ExecHeld start heap exec single s' := by
  refine h.update (fun x hit one two => keep x (outside_iff.mpr fun r mem own => ?_)) separator
    budget filled
  rcases gap r mem with away | part | part
  · exact away x own hit
  · exact one (part x own)
  · exact two (part x own)

end BtcLean.Impl.ISA.X86.Interpreter
