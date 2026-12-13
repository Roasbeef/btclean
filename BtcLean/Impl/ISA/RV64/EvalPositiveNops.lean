import BtcLean.Impl.ISA.RV64.EvalNopPrefix
import BtcLean.Impl.ISA.RV64.EvalPositiveReturn
import BtcLean.Impl.ISA.Spend.Nops

/-!
  # The RV64 interpreter return after a counted prefix

  The positive constant already requires the dispatch table,
  inverse of three and an unallocated stack. Every OP_NOP reads
  that same data before either allocation occurs.

  Checked claims:
  * For every legal OP_NOP count and each OP_1 through OP_16, the
    interpreter returns with one encoded number.
  * The stack item agrees with the independent base interpreter.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Numeric

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {live : Word → Prop} {p : Permissions} {r : Nat → Word}
  {m : Memory} {base low sp guard canary data stop buf fresh : Word}
  {n count : Nat} {op : UInt8} {response : State → Option State}

/-- The original data for the positive handler supplies the inputs
for all earlier OP_NOPs given access to their dispatch entry. -/
theorem Positive.nopInputs (env : Positive p live m r base sp low guard canary n)
    (read : DataAccess p.readable (base + 1318 + 0x365c6e#64 + BitVec.ofNat 64 (4 * 18)) 4) :
    NopInputs p m r base sp := by
  have loc := readerBase (sp := sp) (low := low) env.number.stack
  have eq : base + 460 + 0x2ab2ac#64 = base + 1318 + -0x1a28 + 0x2ac97a#64 := by
    simp only [BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  have stack := env.move.stackVec
  refine ⟨env.table, read, env.tableSafe, ?_, ?_, ?_, stack.2.1, stack.2.2.2.1,
    ⟨⟨env.reserved.away.flip, env.separate⟩, ?_⟩, 0, 0, by decide, env.empty.1, env.empty.2.1⟩
  · rw [eq]
    exact env.move.inv.1
  · rw [eq]
    exact env.move.inv.2.1
  · rw [eq, loc]
    exact ⟨env.inv, env.move.inv.2.2⟩
  · rw [loc]
    exact stack.2.2.2.2.1

/-- For up to 201 OP_NOPs followed by OP_1 through OP_16, the linked
RV64 base interpreter returns true with the number on the stack. -/
theorem returns_positiveNops
    (prog : Program p m base sp guard canary r data stop (List.replicate count 97 ++ [op]))
    (apart : DisjointRead (sp + -112) 112 (r 11) 32)
    (readable : Span p.readable data (count + 1))
    (read : DataAccess p.readable (base + 1318 + 0x365c6e#64 + BitVec.ofNat 64 (4 * 18)) 4)
    (limit : count ≤ 201)
    (pos : 0 < n) (bound : n ≤ 16) (opcode : op.toNat = 80 + n)
    (env : Positive p live m r base sp low guard canary n)
    (runtime : Allocations p live response base low ⟨base, r, m⟩) :
    ∃ before after buf fresh,
      Both p live response (base + 1318) low buf fresh ⟨base, r, m⟩ before ∧
      (∃ width, fetch before = some (.jalr 0 1 0, width)) ∧ CheckedStep p before after ∧
      Success p live r m low sp n buf fresh after := by
  have endPtr : data + word count + 1 = stop := by
    have distance := prog.view.distance
    rw [List.length_append, List.length_replicate, List.length_singleton,
      word, BitVec.ofNat_add] at distance
    rw [BitVec.add_assoc, show word count + 1 = stop - data from distance.symm,
      BitVec.add_comm, BitVec.sub_add_cancel]
  have path := afterNops prog (env.nopInputs read) apart (by simpa using readable)
    (by simp only [List.length_append, List.length_replicate, List.length_singleton]; omega)
    (op := op) (tail := []) rfl limit (.inr (by omega))
  exact finishPositive path endPtr pos bound opcode env runtime

/-- The item stored by the interpreter after all OP_NOPs equals the
independent evaluator's result for this script. -/
theorem Success.refinesNops {t : State} (ok : Success p live r m low sp n buf fresh t)
    (limit : count ≤ 201) (pos : 0 < n) (bound : n ≤ 16) (opcode : op.toNat = 80 + n)
    (flags : Script.Flags) (checker : Script.SignatureChecker) :
    ∃ item, Script.eval flags .base checker 0 (List.replicate count 97 ++ [op]) [] = .ok [item] ∧
      Output.Header t.mem (r 10) fresh (fresh + 24) (fresh + 24) ∧
      Output.Holds t.mem fresh buf (buf + 1) item := by
  obtain ⟨_, _, _, _, _, header, holds, _⟩ := ok
  exact ⟨_, Spend.eval_positiveNops flags checker limit pos bound opcode, header, holds⟩

end BtcLean.Impl.ISA.RV64.Eval.Numeric
