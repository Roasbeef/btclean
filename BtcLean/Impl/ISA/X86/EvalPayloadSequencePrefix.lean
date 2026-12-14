import BtcLean.Impl.ISA.X86.EvalPayloadSequenceStep
import BtcLean.Impl.ISA.X86.EvalPayloadSequenceBegin

/-!
  # Induction over an arbitrary prefix of x86-64 script pushes

  The stack depth and cursor come from the linked execution. The
  induction stops at any requested prefix through item 1,000, so a
  later item need not satisfy the stack limit for this theorem.

  Checked claims:
  * Each remaining token advances the history by one checked iteration.
  * The occupied items extend the initial stack by exactly the chosen
    prefix in script order, with the exact unconsumed suffix.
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

variable {suffix : List UInt8} {start loop call : State} {finish cursor : Word}

namespace Sequence

variable {program : List UInt8} {h : Mark} {dest : Word}

/-- Up to the stack-size bound, the linked interpreter appends exactly
the requested number of payloads and retains the remaining push sequence. -/
theorem runPrefix {more : List Script.Token}
    (prog : Program p m (bias + coreAMD64EvalScriptBase) sp fs err canary ret r data stop program)
    (env : Inputs p live m r (bias + coreAMD64EvalScriptBase) sp low fs err canary
      data program.length)
    (object : Numeric.Outside live low (r 7) (r 6) 32)
    (runtime : Runtime p live response bias fn sp low fs err canary ret data stop r f m
      program tokens)
    (run : History p live response bias fn sp low fs data stop program
      ⟨bias + coreAMD64EvalScriptBase, r, f, m, fs⟩ h)
    (state : Current p live r m (bias + coreAMD64EvalScriptBase) low sp fs err ret stop h)
    (remaining : Suffix data program h.cursor h.rest)
    (seq : Spend.PushSequence h.rest more)
    (take : Nat) (fits : take ≤ more.length) (small : h.items.length + take ≤ 1000) :
    let base := bias + coreAMD64EvalScriptBase
    ∃ g, History p live response bias fn sp low fs data stop program ⟨base, r, f, m, fs⟩ g ∧
      Current p live r m base low sp fs err ret stop g ∧ Suffix data program g.cursor g.rest ∧
      Spend.PushSequence g.rest (more.drop take) ∧
      g.items.map Prod.snd = h.items.map Prod.snd ++ (more.take take).map Script.Token.data := by
  induction take generalizing h more with
  | zero => exact ⟨h, run, state, remaining, by simpa, by simp⟩
  | succ take ih =>
    cases pending : h.rest with
    | nil =>
      rw [seq.nil_iff.mp pending, List.length_nil] at fits
      omega
    | cons op tail =>
      rw [pending] at seq remaining
      obtain ⟨token, rest, restTokens, rfl, parse, pos, bound, suffix⟩ := seq.read
      obtain ⟨g, ptr, next, point, later, atRest, items⟩ :=
        state.step prog env object runtime run pending remaining parse pos bound (by omega)
      rw [← atRest] at suffix
      obtain ⟨last, trace, current, bytes, left, order⟩ :=
        ih next point later suffix (by simpa using fits)
          (by simp only [items, List.length_append, List.length_cons, List.length_nil]; omega)
      exact ⟨last, trace, current, bytes, left, by simp [order, items]⟩

end Sequence

end BtcLean.Impl.ISA.X86.Eval.Payload
