import BtcLean.Impl.ISA.X86.EvalPayloadExcessInsert
import BtcLean.Impl.ISA.Spend.PushSequenceOverLimit

/-!
  # Excess push sequences in the linked x86-64 interpreter

  The first item initializes the reader and the stack. The next
  999 pushes complete successfully. The interpreter reads and
  inserts one more payload before its stack-depth test fails.

  Checked claims:
  * Only the first 1,001 payloads are inserted, even with further pushes.
  * With exactly 1,001 pushes the cursor reaches the script end.
  * The returned failure agrees with the independent base evaluator.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Payload

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.Core.StackItems
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Tokenizer (word)
open StackCopy (DataAllocation)
open GetOp (deletePC)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop} {r : Nat → Word} {m heap out : Memory} {f : Flags}
  {base sp low fs err canary ret data stop array buf last a : Word} {items : Items}
  {k n cap count : Nat} {response : State → Option State} {s t : State} {script : Word}

variable {bias fn ptr : Word} {op : UInt8} {program tail rest : List UInt8}
  {tokens : List Script.Token} {token : Script.Token} {h : Mark} {start u : State}

/-- At and above depth 1,001, the first excess push leaves the
complete occupied prefix, the exact unconsumed suffix and a false
return after the checked reader cleanup. -/
theorem firstExcess
    (prog : Program p m (bias + coreAMD64EvalScriptBase) sp fs err canary ret r data stop
      (op :: tail))
    (env : Inputs p live m r (bias + coreAMD64EvalScriptBase) sp low fs err canary data
      (op :: tail).length)
    (empty : Output.Header m (r 7) 0 0 0) (apart : Eval.Outside err (r 9) (r 7) 24)
    (object : Numeric.Outside live low (r 7) (r 6) 32)
    (small : (op :: tail).length ≤ 10000) (off : (r 2).truncate 32 &&& 64 = 0)
    (seq : Spend.PushSequence (op :: tail) tokens) (depth : 1001 ≤ tokens.length)
    (runtime : Sequence.Runtime p live response bias fn sp low fs err canary ret data stop r f m
      (op :: tail) tokens)
    (cleanup : Excess.Cleanup p live response bias fn sp low fs data stop (op :: tail)
      ⟨bias + coreAMD64EvalScriptBase, r, f, m, fs⟩) :
    let base := bias + coreAMD64EvalScriptBase
    ∃ array count items cursor rest back,
      Excess.Reached p live response bias fn sp low fs data stop (op :: tail) ⟨base, r, f, m, fs⟩
        array count items cursor rest back ∧
      items.map Prod.snd = (tokens.take 1001).map Script.Token.data ∧
      Sequence.Suffix data (op :: tail) cursor rest ∧ Spend.PushSequence rest (tokens.drop 1001) ∧
      Returns p back (Excess.Failed p live r sp low fs err ret array count items cursor m) := by
  obtain ⟨first, rest, more, rfl, parse, pos, size, later⟩ := seq.read
  obtain ⟨h, heap, ptr, run, state, remaining, exit, atRest, items⟩ :=
    Sequence.begin prog env empty apart small off parse pos size runtime
  have fits : 1000 ≤ more.length := by simpa using depth
  rw [← atRest] at later
  obtain ⟨g, path, current, suffix, pending, order⟩ :=
    Sequence.runPrefix prog env object runtime run state remaining later 999
      (by omega) (by simp [items])
  have full : g.items.length = 1000 := by
    have lengths := congrArg List.length order
    simp only [List.length_map, List.length_append, items, List.length_nil,
      List.length_cons, List.length_take] at lengths
    omega
  cases left : g.rest with
  | nil =>
    have empty := congrArg List.length (pending.nil_iff.mp left)
    rw [List.length_drop, List.length_nil] at empty
    omega
  | cons next bytes =>
    rw [left] at suffix pending
    obtain ⟨token, rest, extras, eq, parsed, valid, bound, unread⟩ := pending.read
    obtain ⟨array, count, ptr, back, reached, failed⟩ :=
      Excess.insert prog env object runtime cleanup path current exit left suffix parsed
        valid bound full
    refine ⟨_, _, _, _, _, _, reached, ?_, suffix.drop parsed, ?_, failed⟩
    · rw [List.take_succ_cons, List.take_add (i := 999) (j := 1), eq]
      simp [order, items]
    rw [List.drop_succ_cons, ← List.drop_drop (i := 1) (j := 999), eq]
    exact unread

/-- For exactly 1,001 legal data pushes the linked interpreter
returns false after consuming every byte and appending every payload. -/
theorem returns_sequenceOverLimit
    (prog : Program p m (bias + coreAMD64EvalScriptBase) sp fs err canary ret r data stop
      (op :: tail))
    (env : Inputs p live m r (bias + coreAMD64EvalScriptBase) sp low fs err canary data
      (op :: tail).length)
    (empty : Output.Header m (r 7) 0 0 0) (apart : Eval.Outside err (r 9) (r 7) 24)
    (object : Numeric.Outside live low (r 7) (r 6) 32)
    (small : (op :: tail).length ≤ 10000) (off : (r 2).truncate 32 &&& 64 = 0)
    (seq : Spend.PushSequence (op :: tail) tokens) (depth : tokens.length = 1001)
    (runtime : Sequence.Runtime p live response bias fn sp low fs err canary ret data stop r f m
      (op :: tail) tokens)
    (cleanup : Excess.Cleanup p live response bias fn sp low fs data stop (op :: tail)
      ⟨bias + coreAMD64EvalScriptBase, r, f, m, fs⟩) :
    let base := bias + coreAMD64EvalScriptBase
    ∃ array count items back,
      Excess.Reached p live response bias fn sp low fs data stop (op :: tail) ⟨base, r, f, m, fs⟩
        array count items stop [] back ∧
      items.map Prod.snd = tokens.map Script.Token.data ∧
      Returns p back (Excess.Failed p live r sp low fs err ret array count items stop m) := by
  obtain ⟨array, count, items, cursor, rest, back, path, order, suffix, done, failed⟩ :=
    firstExcess prog env empty apart object small off seq depth.ge runtime cleanup
  have exhausted := done.nil_iff.mpr (by rw [← depth, List.drop_length])
  subst rest
  have last := suffix.done prog.view
  subst cursor
  rw [← depth, List.take_length] at order
  exact ⟨array, count, items, back, path, order, failed⟩

/-- The checked return at the script end represents the independent
evaluator's stackSize error and leaves the supplied status outside
the retired helper frame set to seven. -/
theorem Excess.Failed.refines
    (post : Excess.Failed p live r sp low fs err ret array count items stop m t)
    (seq : Spend.PushSequence program tokens) (small : program.length ≤ 10000)
    (order : items.map Prod.snd = tokens.map Script.Token.data)
    (flags : Script.Flags) (checker : Script.SignatureChecker) :
    Script.eval flags .base checker 0 program [] = .error .stackSize ∧
      t.regs 0 = 0 ∧ Contents t.mem array items ∧
      (err ≠ 0 → DisjointRead (low + 16) 120 err 4 →
        (readLE t.mem err 4).truncate 32 = 7) := by
  have lengths := congrArg List.length order
  rw [List.length_map, List.length_map, post.depth] at lengths
  exact ⟨Spend.eval_pushSequenceOverLimit flags checker seq small lengths.symm,
    post.no, post.stored.1, post.status⟩

end BtcLean.Impl.ISA.X86.Eval.Payload
