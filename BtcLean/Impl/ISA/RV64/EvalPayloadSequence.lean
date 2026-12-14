import BtcLean.Impl.ISA.RV64.EvalPayloadSequenceFinish

/-!
  # Returning from RV64 EvalScript after a sequence of data pushes

  The first push initializes a reader and a single stack slot.
  Each later read may grow the reader. Each insertion either
  fills a spare slot or grows the array. All calls share one
  responder, including the optional linked bulk copies.

  Checked claims:
  * A nonempty sequence of at most 1000 complete, nonempty data
    pushes returns success with every payload stored in script order.
  * Reading these stack slots in reverse gives the independent
    base evaluator's stack with the last item on top.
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

/-- With a null initial stack and minimal-push policy off, the linked
interpreter reads every complete push, releases the temporary reader
and returns the full stack to its caller in chronological order. -/
theorem returns_sequence
    (setup : Sequence.Setup p live m r bias fn sp guard canary data stop (op :: tail))
    (seq : Spend.PushSequence (op :: tail) tokens) (limit : tokens.length ≤ 1000)
    (heap : Sequence.Runtime p live response bias fn sp
      ⟨bias + coreRV64EvalScriptBase, r, m⟩ tokens) :
    let base := bias + coreRV64EvalScriptBase
    ∃ array capacity items back,
      Sequence.Run p live response bias fn sp ⟨base, r, m⟩ array capacity items back ∧
      items.map Prod.snd = tokens.map Script.Token.data ∧
      Returns p back (Sequence.Success p live r sp array capacity items m) := by
  obtain ⟨items, array, count, buf, cap, t, reached, pc, state, order⟩ :=
    Sequence.toSuccess setup seq limit heap
  obtain ⟨storage, scratch⟩ := state.stack.free setup.env.child
  have cleanup := heap.release items array count buf cap t reached pc order state.stack storage
    scratch
  obtain ⟨back, via, result⟩ := Sequence.finish setup state pc cleanup
  exact ⟨array, count, items, back, ⟨buf, cap, t, reached, pc, via⟩, order, result⟩

/-- The independent base evaluator succeeds with exactly the linked
stack's occupied slots read from the end toward the beginning. -/
theorem Sequence.Success.refines
    (post : Sequence.Success p live r sp array count items m t)
    (seq : Spend.PushSequence program tokens) (small : program.length ≤ 10000)
    (limit : tokens.length ≤ 1000) (order : items.map Prod.snd = tokens.map Script.Token.data)
    (flags : Script.Flags) (checker : Script.SignatureChecker) :
    Script.eval flags .base checker 0 program [] = .ok (items.map Prod.snd).reverse ∧
    t.regs 10 = 1 ∧ Contents t.mem array items := by
  rw [Spend.eval_pushSequence flags checker seq small limit, order]
  exact ⟨rfl, post.2.2.1, post.2.2.2.2.2.1.1⟩

end BtcLean.Impl.ISA.RV64.Eval.Payload
