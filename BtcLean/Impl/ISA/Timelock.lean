import BtcLean.Impl.ISA.HandlerNumbers
import BtcLean.Impl.ISA.LoopOnStack
import BtcLean.Impl.ISA.Spend.BodyAligned
import BtcLean.Impl.ISA.TimeWords
import BtcLean.Script.Spend.Checker

/-!
  # The timelock opcodes on the main stack

  OP_CHECKLOCKTIMEVERIFY and OP_CHECKSEQUENCEVERIFY look at the top item and at
  the transaction. They leave the stack as it is, or they fail. This module
  connects the checker of the Script rule with the transaction in memory.

  Checked claims:
  * The rules only use the main stack.
  * The two checks depend only on the lock time, the version and the sequence
    number that the engine holds.
-/

namespace BtcLean.Impl.ISA.Handler

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item Seen)
open BtcLean.Impl.ISA.RV64 (DataAccess Permissions Span)
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script BtcLean.Script.Interpreter

/-- What the loop knows about the transaction. The checker of the rule is the
one of this spend, and the engine holds its transaction and its index. -/
structure TimeGiven (p : Permissions) (I : Word → Prop) (spend : SpendContext)
    (checker : SignatureChecker) (vm : Word) (m : Memory) : Prop where
  /-- The transaction can be read, and it does not change. -/
  tx : TxRead.Spans (Seen p I) m (vm + 8)
  /-- Its parts are aligned. -/
  lined : TxRead.Aligned m (vm + 8)
  /-- It is the transaction of the spend. -/
  body : spend.tx.body = TxRead.body m (vm + 8)
  /-- The index can be read, and it does not change. -/
  held : Span (Seen p I) (vm + 72) 8
  /-- The index names an input. -/
  index : readLE m (vm + 72) 8 = word spend.index ∧ spend.index < TxRead.count m (vm + 16)
  /-- The two checks. -/
  checks : checker.checkLockTime = spend.checkLockTime ∧
    checker.checkSequence = spend.checkSequence

/-- The lock time check on numbers. -/
def lockPasses (lock _version sequence : Nat) (n : Int) : Bool :=
  decide (((lock < 500000000 ∧ n < 500000000) ∨ (500000000 ≤ lock ∧ 500000000 ≤ n)) ∧
    n ≤ lock ∧ sequence ≠ 0xffffffff)

/-- The check of a relative lock time on numbers. -/
def sequencePasses (_lock version sequence : Nat) (n : Int) : Bool :=
  n.toNat.testBit 31 || decide (2 ≤ version ∧ sequence.testBit 31 = false ∧
    ((sequence &&& 0x40ffff < 0x400000 ∧ n.toNat &&& 0x40ffff < 0x400000) ∨
      (0x400000 ≤ sequence &&& 0x40ffff ∧ 0x400000 ≤ n.toNat &&& 0x40ffff)) ∧
    n.toNat &&& 0x40ffff ≤ sequence &&& 0x40ffff)

/-- A timelock rule on the main stack: without its flag it does nothing. -/
def timeStack (flag : Bool) (passes : Int → Bool) (stack : List (List UInt8)) :
    Except ScriptError (List (List UInt8)) :=
  if !flag then .ok stack else
  match stack with
  | [] => .error .invalidStackOperation
  | top :: _ => match ScriptNum.read false 5 top with
    | none => .error .invalidNumber
    | some n => if n < 0 then .error .negativeLockTime
      else if passes n then .ok stack else .error .unsatisfiedLockTime

/-- Bit 2 of the flag word is a policy flag, and it is clear. -/
theorem flagWord_quiet (flags : Script.Flags) : Spend.flagWord flags &&& 4 = 0 := by
  cases flags
  decide +revert +kernel

/-- Bit 3 is CHECKLOCKTIMEVERIFY. -/
theorem flagWord_lockTime (flags : Script.Flags) :
    Spend.flagWord flags &&& 8 = if flags.checkLockTimeVerify then 8 else 0 := by
  cases flags
  decide +revert +kernel

/-- Bit 4 is CHECKSEQUENCEVERIFY. -/
theorem flagWord_sequence (flags : Script.Flags) :
    Spend.flagWord flags &&& 16 = if flags.checkSequenceVerify then 16 else 0 := by
  cases flags
  decide +revert +kernel

/-- OP_CHECKLOCKTIMEVERIFY only uses the main stack. -/
theorem lockTime_stack {ctx : Context} : OnStack ctx 0xb1 fun _ =>
    timeStack ctx.flags.checkLockTimeVerify ctx.checker.checkLockTime := by
  refine ⟨rfl, fun _ _ st => ?_⟩
  change checkLockTimeVerify ctx st = _
  unfold checkLockTimeVerify timeStack
  cases ctx.flags.checkLockTimeVerify
  · rfl
  rcases eq : st.stack with _ | ⟨top, rest⟩
  · rfl
  dsimp only
  cases ScriptNum.read false 5 top with
  | none => rfl
  | some n =>
    dsimp only
    split_ifs <;> simp [Except.map, ← eq]

/-- OP_CHECKSEQUENCEVERIFY only uses the main stack. -/
theorem sequence_stack {ctx : Context} : OnStack ctx 0xb2 fun _ =>
    timeStack ctx.flags.checkSequenceVerify
      fun n => n.toNat.testBit 31 || ctx.checker.checkSequence n := by
  refine ⟨rfl, fun _ _ st => ?_⟩
  change checkSequenceVerify ctx st = _
  unfold checkSequenceVerify timeStack
  cases ctx.flags.checkSequenceVerify
  · rfl
  rcases eq : st.stack with _ | ⟨top, rest⟩
  · rfl
  dsimp only
  cases ScriptNum.read false 5 top with
  | none => rfl
  | some n =>
    by_cases low : n < 0 <;> by_cases bit : n.toNat.testBit 31 = true <;>
      by_cases pass : ctx.checker.checkSequence n = true <;>
        simp [Except.map, ← eq, low, bit, pass]

/-- The low half of a word is the number in its first four bytes. -/
theorem read_low {m : Memory} {a : Word} :
    readLE m a 4 = ((readLE m a 8).truncate 32).zeroExtend 64 := by
  simp only [readLE]
  bv_decide

/-- A number of four bytes as a register value. -/
theorem read_four {m : Memory} {a : Word} {v : UInt32}
    (h : UInt32.ofBitVec ((readLE m a 4).truncate 32) = v) :
    readLE m a 4 = word v.toNat ∧ v.toNat < 2 ^ 32 := by
  subst h
  refine ⟨?_, UInt32.toNat_lt _⟩
  have small : (readLE m a 4).toNat < 2 ^ 32 := by
    rw [read_low, BitVec.toNat_setWidth]
    exact lt_of_le_of_lt (Nat.mod_le _ _) (BitVec.isLt _)
  apply BitVec.eq_of_toNat_eq
  rw [word, BitVec.toNat_ofNat]
  change _ = ((readLE m a 4).truncate 32).toNat % 2 ^ 64
  rw [BitVec.truncate, BitVec.toNat_setWidth]
  omega

variable {p : Permissions} {I : Word → Prop} {spend : SpendContext} {checker : SignatureChecker}
  {vm : Word} {m start : Memory}

/-- The words that the opcodes read, and the checks in terms of them. -/
theorem TimeGiven.words (h : TimeGiven p I spend checker vm start)
    (same : ∀ x, I x → m x = start x) : ∃ lock version sequence,
      TimeWords p m vm spend.index lock version sequence ∧
      checker.checkLockTime = lockPasses lock version sequence ∧
      (fun n => n.toNat.testBit 31 || checker.checkSequence n) =
        sequencePasses lock version sequence := by
  have keep : ∀ x, Seen p I x → m x = start x := fun x seen => same x seen.2
  have head (off n : Nat) (fits : off + n ≤ 64) (lined : off % n = 0)
      (small : n = 4 ∨ n = 8) :
      DataAccess p.readable (vm + 8 + word off) n ∧
        readLE m (vm + 8 + word off) n = readLE start (vm + 8 + word off) n := by
    have part := h.tx.header.field off n fits
    refine ⟨⟨?_, part.mono fun _ h => h.1⟩, TxRead.Spans.keep keep part⟩
    have := h.lined.header
    rw [BitVec.toNat_add, word, BitVec.toNat_ofNat]
    rcases small with rfl | rfl <;> omega
  have at_ (a b : Nat) : vm + word a + word b = vm + word (a + b) := by
    rw [BitVec.add_assoc, word, word, word, ← BitVec.ofNat_add]
  obtain ⟨lockA, lockK⟩ := head 56 4 (by decide) (by decide) (.inl rfl)
  obtain ⟨verA, verK⟩ := head 0 4 (by decide) (by decide) (.inl rfl)
  obtain ⟨tabA, tabK⟩ := head 8 8 (by decide) (by decide) (.inr rfl)
  obtain ⟨cntA, cntK⟩ := head 16 8 (by decide) (by decide) (.inr rfl)
  rw [show vm + 8 + word 56 = vm + 64 from at_ 8 56] at lockA lockK
  rw [show vm + 8 + word 0 = vm + 8 from at_ 8 0] at verA verK
  rw [show vm + 8 + word 8 = vm + 16 from at_ 8 8] at tabA tabK
  rw [show vm + 8 + word 16 = vm + 24 from at_ 8 16] at cntA cntK
  have ins := h.tx.ins
  have inLined := h.lined.ins
  have rows := h.tx.input
  have rowsLined := h.lined.input
  have base : vm + 8 + 8 = vm + 16 := at_ 8 8
  rw [base] at ins inLined rows rowsLined
  obtain ⟨index, inside⟩ := h.index
  have entry := ins.field (8 * spend.index) 8 (by omega)
  have row := (rows _ inside).field 88 4 (by decide)
  have entryK : TxRead.entry m (vm + 16) spend.index =
      TxRead.entry start (vm + 16) spend.index := by
    unfold TxRead.entry
    rw [tabK]
    exact TxRead.Spans.keep keep entry
  have countK : TxRead.count start (vm + 16) = (readLE m (vm + 24) 8).toNat := by
    rw [TxRead.count, show vm + 16 + 8 = vm + 24 from at_ 16 8, cntK]
  have body := h.body
  have input : spend.input = some (TxRead.input start
      (TxRead.entry start (vm + 16) spend.index)) := by
    unfold SpendContext.input
    rw [body]
    have lt : spend.index < (TxRead.body start (vm + 8)).inputs.val.length := by
      rw [TxRead.body_inputs, base]
      exact inside
    rw [List.getElem?_eq_getElem lt]
    refine congrArg some ((TxRead.table_get lt).trans ?_)
    rw [base]
  have lockV : UInt32.ofBitVec ((readLE m (vm + 64) 4).truncate 32) =
      spend.tx.body.lockTime := by
    rw [body, lockK, read_low]
    change _ = UInt32.ofBitVec ((readLE start (vm + 8 + 56) 8).truncate 32)
    rw [show vm + 8 + 56 = vm + 64 from at_ 8 56]
    congr 1
    simp
  have verV : UInt32.ofBitVec ((readLE m (vm + 8) 4).truncate 32) =
      spend.tx.body.version := by
    rw [body, verK, read_low]
    change _ = UInt32.ofBitVec ((readLE start (vm + 8) 8).truncate 32)
    congr 1
    simp
  have seqK := TxRead.Spans.keep keep row
  have rowLined := rowsLined _ inside
  have seqV : UInt32.ofBitVec ((readLE m (TxRead.entry m (vm + 16) spend.index + 88) 4).truncate
      32) = (TxRead.input start (TxRead.entry start (vm + 16) spend.index)).sequence := by
    rw [entryK]
    exact congrArg (fun w : Word => UInt32.ofBitVec (w.truncate 32)) seqK
  generalize TxRead.input start (TxRead.entry start (vm + 16) spend.index) = record at input seqV
  refine ⟨_, _, _, {
    lock := ⟨lockA, read_four lockV⟩
    version := ⟨verA, read_four verV⟩
    table := tabA
    count := ⟨cntA, countK ▸ inside⟩
    index := ⟨⟨?_, h.held.mono fun _ h => h.1⟩, (TxRead.Spans.keep keep h.held).trans index⟩
    entry := ⟨?_, ?_⟩
    sequence := ⟨⟨?_, ?_⟩, read_four seqV⟩ }, ?_, ?_⟩
  · have := h.lined.header
    rw [BitVec.toNat_add, show (8 : Word).toNat = 8 from rfl] at this
    rw [BitVec.toNat_add, show (72 : Word).toNat = 72 from rfl]
    omega
  · rw [tabK, BitVec.toNat_add, word, BitVec.toNat_ofNat]
    omega
  · rw [tabK]
    exact entry.mono fun _ h => h.1
  · rw [entryK, BitVec.toNat_add, show (88 : Word).toNat = 88 from rfl]
    omega
  · rw [entryK]
    exact row.mono fun _ h => h.1
  · rw [h.checks.1]
    funext n
    simp only [SpendContext.checkLockTime, input, lockPasses]
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq,
      ← UInt32.toNat_inj]
    simp only [UInt32.reduceToNat, SpendContext.lockTimeThreshold]
    omega
  · rw [h.checks.2]
    funext n
    simp only [SpendContext.checkSequence, input, sequencePasses]
    congr 1
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      UInt32.le_iff_toNat_le, UInt32.reduceToNat]
    simp only [SpendContext.sequenceLockTimeMask, SpendContext.sequenceLockTimeTypeFlag]
    tauto

end BtcLean.Impl.ISA.Handler
