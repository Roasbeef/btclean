import BtcLean.Impl.ISA.RV64.EvalPayloadExcessEntry
import BtcLean.Impl.ISA.RV64.EvalPayloadExcessFinish

/-!
  # RV64 EvalScript at the first stack-size error

  The program contains at least 1001 complete, nonempty pushes.
  The interpreter starts with an empty stack and minimal-push
  policy disabled. Runtime responses are required only at the
  specified library and allocator boundaries.

  Checked claims:
  * The linked interpreter returns false with 1001 items still present.
  * The checked cursor identifies the exact remaining script bytes.
  * For exactly 1001 pushes the independent evaluator reports stackSize.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Payload

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open StackItems (Items withItems withRegion Contents Owned)

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop} {response : State → Option State}
  {base bias fn sp guard canary data stop cursor buf fresh ptr dest array addr a : Word}
  {r regs : Nat → Word} {m heap out : Memory} {s t u v : State} {cap count n k j : Nat}
  {token : Script.Token} {op : UInt8} {program tail rest suffix bytes : List UInt8}
  {items : Items} {tokens : List Script.Token}

/-- The 1001st successful read and insertion cause the first size
error. The caller recovers the occupied prefix, optional status seven
and the cursor pointing to the remaining unexecuted pushes. -/
theorem firstExcess
    (setup : Sequence.Setup p live m r bias fn sp guard canary data stop (op :: tail))
    (seq : Spend.PushSequence (op :: tail) tokens) (depth : 1001 ≤ tokens.length)
    (status : r 16 ≠ 0 → DisjointRead (sp + -112) 112 (r 16) 4)
    (heap : Excess.Runtime p live response bias fn sp
      ⟨bias + coreRV64EvalScriptBase, r, m⟩ tokens) :
    let base := bias + coreRV64EvalScriptBase
    ∃ array items cursor rest back,
      Excess.Run p live response bias fn sp ⟨base, r, m⟩ array items back ∧
      items.map Prod.snd = (tokens.take 1001).map Script.Token.data ∧
      Sequence.Source p live sp stop r m cursor rest ∧
      Spend.PushSequence rest (tokens.drop 1001) ∧
      Returns p back (fun t => Excess.Failed p live r sp array items m t ∧
        readLE t.mem (sp + 208#64) 8 = cursor) := by
  obtain ⟨items, array, buf, cap, here, suffix, t, reached, pc, state, src, rem, order⟩ :=
    Excess.toError setup seq depth heap.sequence
  obtain ⟨storage, scratch⟩ := state.stack.free setup.env.child
  have cleanup := heap.release items array buf cap t reached pc state.depth state.stack
    storage scratch
  obtain ⟨back, via, result⟩ := Excess.finish setup state pc status cleanup
  exact ⟨array, items, here, suffix, back, ⟨buf, cap, t, reached, pc, via⟩,
    order, src, rem, result⟩

/-- For exactly 1001 complete pushes, all payloads are installed in
script order before the linked stack-size error and false return. -/
theorem returns_excess
    (setup : Sequence.Setup p live m r bias fn sp guard canary data stop (op :: tail))
    (seq : Spend.PushSequence (op :: tail) tokens) (depth : tokens.length = 1001)
    (status : r 16 ≠ 0 → DisjointRead (sp + -112) 112 (r 16) 4)
    (heap : Excess.Runtime p live response bias fn sp
      ⟨bias + coreRV64EvalScriptBase, r, m⟩ tokens) :
    let base := bias + coreRV64EvalScriptBase
    ∃ array items back,
      Excess.Run p live response bias fn sp ⟨base, r, m⟩ array items back ∧
      items.map Prod.snd = tokens.map Script.Token.data ∧
      Returns p back (Excess.Failed p live r sp array items m) := by
  obtain ⟨array, items, _, _, back, run, order, _, _, before, out, path, dec, ret, result, _⟩ :=
    firstExcess setup seq depth.ge status heap
  rw [← depth, List.take_length] at order
  exact ⟨array, items, back, run, order, before, out, path, dec, ret, result⟩

/-- With the full sequence in the stack, the independent base evaluator
agrees on the stack-size failure, observed as false and status seven. -/
theorem Excess.Failed.refines
    (post : Excess.Failed p live r sp array items m t)
    (seq : Spend.PushSequence program tokens) (small : program.length ≤ 10000)
    (order : items.map Prod.snd = tokens.map Script.Token.data)
    (flags : Script.Flags) (checker : Script.SignatureChecker) :
    Script.eval flags .base checker 0 program [] = .error .stackSize ∧
      t.regs 10 = 0 ∧ Contents t.mem array items ∧
      (r 16 ≠ 0 → (readLE t.mem (r 16) 4).truncate 32 = 7) := by
  obtain ⟨_, _, value, slot, depth, _, stored, _⟩ := post
  have lengths := congrArg List.length order
  rw [List.length_map, List.length_map, depth] at lengths
  exact ⟨Spend.eval_pushSequenceOverLimit flags checker seq small lengths.symm,
    value, stored.1, slot⟩

end BtcLean.Impl.ISA.RV64.Eval.Payload
