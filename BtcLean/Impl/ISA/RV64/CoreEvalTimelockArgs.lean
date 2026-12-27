import BtcLean.Impl.ISA.RV64.CoreEvalSpend

/-!
  # What the timelock opcodes need from the checker on RV64

  CheckLockTime and CheckSequence read the checker object, the header of the
  transaction and the sequence number of the input. The other parts of a
  spend depend on the signature version, but these do not. The two entries of
  the method table belong to them.

  Checked claims:
  * `EvalSpend.timelock`: the arguments for an ECDSA signature version
    contain these objects.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (SigVersion CheckContext)
open CoreSpend

/-- The checker at `checker` with its method table at `table` and the
transaction at `tx`. The input index is the one of `ctx`. -/
structure TimelockArgs (p : Permissions) (H : Heap (Data p)) (S : Word × Nat) (base : Memory)
    (checker table tx : Word) (ctx : CheckContext) : Prop where
  /-- The checker belongs to the caller. -/
  object : StackBlock.Foreign (Held p H base) (0#64, S.2) S.1 checker 40
  /-- It is aligned. -/
  objectEven : checker.toNat % 8 = 0
  /-- Its method table. -/
  method : readLE base checker 8 = table
  /-- Its transaction. -/
  txAt : readLE base (checker + 8#64) 8 = tx
  /-- Its input index. -/
  index : readLE base (checker + 20#64) 4 = word ctx.index
  /-- The index is small. -/
  small : ctx.index < 2 ^ 15
  /-- It names an input. -/
  valid : ctx.index < ctx.tx.body.inputs.val.length
  /-- The transaction belongs to the caller. -/
  header : StackBlock.Foreign (Held p H base) (0#64, S.2) S.1 tx 56
  /-- It is aligned. -/
  headerEven : tx.toNat % 8 = 0
  /-- The version. -/
  version : (readLE base (tx + 48#64) 4).truncate 32 = ctx.tx.body.version.toBitVec
  /-- The lock time. -/
  lockTime : (readLE base (tx + 52#64) 4).truncate 32 = ctx.tx.body.lockTime.toBitVec
  /-- The input records are aligned. -/
  rowsEven : (readLE base tx 8).toNat % 8 = 0
  /-- The sequence number of the input belongs to the caller. -/
  row : StackBlock.Foreign (Held p H base) (0#64, S.2) S.1
    (readLE base tx 8 + word (104 * ctx.index) + 72#64) 4
  /-- Its value. -/
  sequence : ∀ input, ctx.input = some input →
    (readLE base (readLE base tx 8 + word (104 * ctx.index) + 72#64) 4).truncate 32 =
      input.sequence.toBitVec
  /-- The two entries of the method table. -/
  methods : TimelockMethods p H S base table

variable {p : Permissions} {H : Heap (Data p)} {S : Word × Nat} {base : Memory} {E : EvalCall}
  {table tx cache : Word} {ctx : CheckContext} {flags : Script.Flags} {version : SigVersion}

/-- The arguments of a spend with an ECDSA signature. -/
theorem EvalSpend.timelock (h : EvalSpend p H lib S base E table tx cache ctx flags version) :
    TimelockArgs p H S base E.checker table tx ctx := by
  have object := h.spend.object
  have body := h.spend.transaction.object
  have valid := h.spend.valid
  have count := body.inputCount
  obtain ⟨input, found⟩ : ∃ input, ctx.input = some input :=
    ⟨_, List.getElem?_eq_getElem valid⟩
  have row := body.input ctx.index input found
  refine ⟨⟨⟨object.read.1, fun i lt => ⟨object.read.2 i lt, object.own i lt⟩⟩, ?_⟩, object.even,
    object.method, object.tx, object.index, by omega, valid, body.header,
    h.spend.transaction.even, body.version, body.lockTime, h.spend.transaction.inputsEven,
    row.record.field 72 4 (by decide), fun input' found' => ?_,
    h.timelocks⟩
  · have := object.away.reads
    change StackBlock.Away (0#64, S.2) S.1 E.checker 40
    unfold StackBlock.Away
    rwa [BitVec.add_zero]
  · cases found.symm.trans found'
    exact row.sequence

end BtcLean.Impl.ISA.RV64.CoreEval
