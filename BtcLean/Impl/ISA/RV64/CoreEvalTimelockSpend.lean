import BtcLean.Impl.ISA.RV64.CoreEvalFixed
import BtcLean.Impl.ISA.RV64.CoreEvalSpend
import BtcLean.Impl.ISA.RV64.CoreEvalTimelockCode
import BtcLean.Impl.ISA.RV64.CoreSequenceCode

/-!
  # The timelock checks on the caller's transaction on RV64

  The caller's checker object leads to the transaction. The two timelock
  checks read a few of its fields.

  Checked claims:
  * `timelockReads`: at any time during the call of EvalScript the fields
    have the values of the reference transaction.
  * `Timelock.body`: the method of an opcode returns the reference answer.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (SigVersion SpendContext)
open CoreSpend
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m : Memory} {cell sp table tx cache num a obj rows back guard : Word} {E : EvalCall}
  {mine : List (Word × Nat)} {k n i : Nat} {ctx : SpendContext} {flags : Script.Flags}
  {version : SigVersion} {input : TxIn} {v : Int} {r : Nat → Word}
  {vers lock sequence : BitVec 32}

/-- The answer of the reference for the fields of the transaction. -/
def Timelock.answer (c : Timelock) (version lock sequence : BitVec 32) (v : Int) : Bool :=
  match c with
  | .lockTime => Spend.lockTimeAnswer lock sequence v
  | .sequence => Spend.sequenceAnswer version sequence v

/-- The method of an opcode returns the answer. -/
theorem Timelock.body (c : Timelock) (code : TimelockCode p m) (room : Room p 65776 1744 0 sp)
    (seen : GuardSeen p m (sp - BitVec.ofNat 64 65776) 67520 cell guard)
    (top : r 2 = sp) (link : r 1 = back) (even : back.toNat % 2 = 0)
    (checker : r 10 = obj) (from_ : r 11 = num)
    (reads : TimelockReads p m obj tx rows num i vers lock sequence v)
    (one : Clear (spots sp timelockSlots) obj 40) (two : Clear (spots sp timelockSlots) tx 56)
    (three : Clear (spots sp timelockSlots) (rows + word (104 * i) + 72#64) 4)
    (four : Clear (spots sp timelockSlots) num 8) :
    CheckedArrives p ⟨c.base, r, m⟩
      (TimelockDone sp back r m (c.answer vers lock sequence v)) := by
  cases c
  · exact lockTimeBody code room seen top link even checker from_ reads one two three four
  · exact sequenceBody code room seen top link even checker from_ reads one two three four

/-- A range of the caller's transaction can be read, is in use and is not on
the stack. -/
private theorem held_range (own : StackBlock.Foreign (Held p H base) (0#64, S.2) S.1 a n) :
    Span p.readable a n ∧ H.Owned base a n ∧ Apart S (a, n) := by
  refine ⟨⟨own.1.1, fun i lt => (own.1.2 i lt).1⟩, fun i lt => (own.1.2 i lt).2, ?_⟩
  have := Apart.of_reads (r := (a, n)) own.2
  rwa [BitVec.add_zero] at this

/-- The slots of a timelock check are on the stack. -/
private theorem slots_away (fixed : EvalFixed p H lib S base start cell E)
    (away : Apart S (a, n)) : Clear (spots E.sp timelockSlots) a n :=
  Clear.apart (r := (a, n)) (List.forall_mem_singleton.mpr
    (away.mono (fixed.frame.slot 18446744073709551584#64 32 (by decide))))

/-- The records of the inputs are aligned. -/
private theorem row_even (even : rows.toNat % 8 = 0) (small : i < 2 ^ 15) :
    (rows + word (104 * i)).toNat % 8 = 0 := by
  rw [BitVec.toNat_add, X86.Counts.value (by omega)]
  omega

/-- The two checks read the fields of the reference transaction. -/
theorem timelockReads (fixed : EvalFixed p H lib S base start cell E)
    (spend : EvalSpend p H S base E table tx cache ctx flags version)
    (work : HeapWork H S base m mine k) (found : ctx.input = some input)
    (numRead : DataAccess p.readable num 8) (number : readLE m num 8 = BitVec.ofInt 64 v)
    (pos : 0 ≤ v) (less : v < 2 ^ 63) :
    TimelockReads p m E.checker tx (readLE base tx 8) num ctx.index
        ctx.tx.body.version.toBitVec ctx.tx.body.lockTime.toBitVec input.sequence.toBitVec v ∧
      Clear (spots E.sp timelockSlots) E.checker 40 ∧ Clear (spots E.sp timelockSlots) tx 56 ∧
      Clear (spots E.sp timelockSlots) (readLE base tx 8 + word (104 * ctx.index) + 72#64) 4 := by
  have object := spend.spend.object
  have body := spend.spend.transaction.object
  have valid := spend.spend.valid
  have row := body.input ctx.index input found
  obtain ⟨headRead, headOwn, headAway⟩ := held_range body.header
  obtain ⟨rowRead, rowOwn, rowAway⟩ := held_range row.record
  have head (o n : Nat) (fit : o + n ≤ 56) :
      readLE m (tx + BitVec.ofNat 64 o) n = readLE base (tx + BitVec.ofNat 64 o) n :=
    work.read (headOwn.field o n fit) (headAway.reads.field o n fit)
  have count := body.inputCount
  have small : ctx.index < 2 ^ 15 := by omega
  have fieldAway : Apart S (readLE base tx 8 + word (104 * ctx.index) + 72#64, 4) :=
    rowAway.mono_right (Part.at_ (s := (readLE base tx 8 + word (104 * ctx.index), 76)) 72#64 4
      (show (72#64 : Word).toNat + 4 ≤ 76 by decide))
  refine ⟨⟨object.read, object.even, (object.field work 8 8 (by decide)).trans object.tx,
    (object.field work 20 4 (by decide)).trans object.index, small, headRead,
    spend.spend.transaction.even, by simpa using head 0 8 (by decide),
    head 48 4 (by decide) ▸ body.version, head 52 4 (by decide) ▸ body.lockTime,
    field_access rowRead (row_even spend.spend.transaction.inputsEven small) 72#64 4 (by decide)
      (by decide), ?_, numRead, number, pos, less⟩,
    slots_away fixed object.away, slots_away fixed headAway, slots_away fixed fieldAway⟩
  exact work.read (rowOwn.field 72 4 (by decide)) fieldAway.reads ▸ row.sequence

end BtcLean.Impl.ISA.RV64.CoreEval
