import BtcLean.Impl.ISA.X86.EvalPayloadSequencePrefix
import BtcLean.Impl.ISA.X86.EvalPayloadSequenceFinish

/-!
  # The x86-64 interpreter executes a nonempty sequence of payload pushes

  The first item initializes both vectors. Later reads can replace their
  temporary storage, and the main stack can grow or reuse existing slots.
  The bound permits every depth from one through 1,000. The caller supplies
  the linked code and an explicit responder for reached external calls.

  Checked claims:
  * The actual interpreter returns true after releasing the reader, with
    every payload in script order and all stack allocations still owned.
  * Reversing those payloads gives the independent base evaluator's stack.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Payload

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)

open StackCopy (DataAllocation beforeMove bothArrays)
open StackItems (Items Owned withItems withRegion Contents)
open Numeric (pushLink pushLink_read)

set_option maxRecDepth 65536

variable {live : Word → Prop} {p : Permissions} {m heap out : Memory} {f : Flags}
  {r regs : Nat → Word}
  {base bias fn sp low fs canary stack old array ptr buf a err ret data stop current : Word}
  {op : UInt8} {tail rest bytes : List UInt8} {token : Script.Token}
  {n d cap k count : Nat} {items : Items} {tokens : List Script.Token}
  {s t u : State} {response : State → Option State}

/-- With minimal-push policy off, any nonempty sequence of complete
nonempty data pushes within script, element and stack limits reaches
the linked RET with true and the entire represented stack. -/
theorem returns_sequence
    (prog : Program p m (bias + coreAMD64EvalScriptBase) sp fs err canary ret r data stop
      (op :: tail))
    (env : Inputs p live m r (bias + coreAMD64EvalScriptBase) sp low fs err canary data
      (op :: tail).length)
    (empty : Output.Header m (r 7) 0 0 0) (apart : Eval.Outside err (r 9) (r 7) 24)
    (object : Numeric.Outside live low (r 7) (r 6) 32)
    (small : (op :: tail).length ≤ 10000) (off : (r 2).truncate 32 &&& 64 = 0)
    (seq : Spend.PushSequence (op :: tail) tokens) (limit : tokens.length ≤ 1000)
    (runtime : Sequence.Runtime p live response bias fn sp low fs err canary ret data stop r f m
      (op :: tail) tokens) :
    let base := bias + coreAMD64EvalScriptBase
    ∃ array count items back,
      Sequence.Reached p live response bias fn sp low fs data stop (op :: tail)
        ⟨base, r, f, m, fs⟩ array count items back ∧
      items.map Prod.snd = tokens.map Script.Token.data ∧
      Returns p back (Sequence.Success p live r sp low fs err ret array count items m) := by
  obtain ⟨token, rest, more, rfl, parse, pos, size, later⟩ := seq.read
  obtain ⟨h, heap, ptr, run, state, remaining, exit, atRest, items⟩ :=
    Sequence.begin prog env empty apart small off parse pos size runtime
  rw [← atRest] at later
  obtain ⟨last, path, current, suffix, done, order⟩ :=
    Sequence.runPrefix prog env object runtime run state remaining later more.length le_rfl
      (by simp only [items, List.length_cons, List.length_nil] at limit ⊢; omega)
  have exhausted := done.nil_iff.mpr (by simp)
  rw [exhausted] at suffix
  have result := current.1
  obtain ⟨storage, scratch⟩ := result.storage.free env.copy.frame
  have cleanup := runtime.cleanup last path current exhausted storage scratch
  obtain ⟨back, release, success⟩ :=
    Sequence.finish env prog.ready.text exit result.frame result.storage result.head
      result.reader.1 result.site result.tls result.regs (result.iter.trans (suffix.done prog.view))
      cleanup
  exact ⟨_, _, _, back, ⟨last, path, exhausted, rfl, rfl, rfl, release⟩,
    by simpa [items] using order, success⟩

/-- The independent base evaluator and the linked interpreter return
the same stack when the machine's occupied slots are read top first. -/
theorem Sequence.Success.refines
    (post : Sequence.Success p live r sp low fs err ret array count items m t)
    (seq : Spend.PushSequence bytes tokens) (small : bytes.length ≤ 10000)
    (limit : tokens.length ≤ 1000) (order : items.map Prod.snd = tokens.map Script.Token.data)
    (flags : Script.Flags) (checker : Script.SignatureChecker) :
    Script.eval flags .base checker 0 bytes [] = .ok (items.map Prod.snd).reverse ∧
      t.regs 0 = 1 ∧ Contents t.mem array items := by
  rw [Spend.eval_pushSequence flags checker seq small limit, order]
  exact ⟨rfl, post.2.2.2.1, post.2.2.2.2.2.2.1.1⟩

end BtcLean.Impl.ISA.X86.Eval.Payload
