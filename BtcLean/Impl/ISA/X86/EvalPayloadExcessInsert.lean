import BtcLean.Impl.ISA.X86.EvalPayloadExcessFinish
import BtcLean.Impl.ISA.X86.EvalPayloadSequencePrefix

/-!
  # The checked x86-64 path to excess depth

  The last successful checkpoint belongs to item 1,000. Reading
  and inserting the next item follows the ordinary interpreter
  path up to the depth test. The error branch then releases the
  temporary payload without consulting any later bytes.

  Checked claims:
  * The error branch is reached immediately after the first excess insertion.
  * The reader delete applies to the allocation at its current capacity.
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

namespace Excess

open Sequence

variable {cursor : Word} {bytes : List UInt8}

variable {bias fn ptr : Word} {op : UInt8} {program tail rest : List UInt8}
  {tokens : List Script.Token} {token : Script.Token} {h : Mark} {start u : State}


/-- Starting at the linked interpreter, a thousand successful
iterations precede one more read, insertion and failed depth test. -/
def Trigger (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (bias fn sp low fs data stop : Word) (program : List UInt8) (start : State)
    (array : Word) (count : Nat) (items : Items) (buf : Word) (cap : Nat)
    (cursor : Word) (rest : List UInt8) (u : State) : Prop :=
  let base := bias + coreAMD64EvalScriptBase
  ∃ h op tail token s ptr t,
    History p live response bias fn sp low fs data stop program start h ∧
    h.items.length = 1000 ∧ h.rest = op :: tail ∧ Script.Token.read op tail = some (token, rest) ∧
    Loaded p live response base sp low fs stop h buf token.data.length s ∧
    cap = max h.cap token.data.length ∧
    Placed p (inserting live buf cap h.items) response bias fn sp low fs (start.regs 7)
      h.array array buf ptr h.items.length h.count count token.data.length s t ∧
    items = h.items ++ [(ptr, token.data)] ∧ cursor = h.cursor + word token.byteSize ∧
    t.pc = base + 684 ∧ CheckedTrace p t u ∧ u.pc = base + 8016

/-- Only the reached error path needs an extra cleanup response.
The reader allocation and scratch can be retired. -/
def Cleanup (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (bias fn sp low fs data stop : Word) (program : List UInt8) (start : State) : Prop :=
  ∀ array count items buf cap cursor rest u,
    Trigger p live response bias fn sp low fs data stop program start
      array count items buf cap cursor rest u →
    Span (fun x => ¬protect live low array count items x) buf cap →
    Span (fun x => ¬protect live low array count items x) (low + 16) 112 →
    Releases p (protect live low array count items) response
      (bias + coreAMD64EvalScriptBase) sp buf cap u

/-- The reached error trace includes the sized release before the
interpreter's final checked instructions. -/
def Reached (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (bias fn sp low fs data stop : Word) (program : List UInt8) (start : State)
    (array : Word) (count : Nat) (items : Items) (cursor : Word) (rest : List UInt8)
    (back : State) : Prop :=
  ∃ buf cap u,
    Trigger p live response bias fn sp low fs data stop program start
      array count items buf cap cursor rest u ∧
    ViaDelete p (protect live low array count items) response
      (bias + coreAMD64EvalScriptBase) sp buf cap u back

/-- A push at depth 1,000 reaches checked cleanup and returns false
with the new item appended and the exact advanced cursor. -/
theorem insert
    (prog : Program p m (bias + coreAMD64EvalScriptBase) sp fs err canary ret r data stop program)
    (env : Inputs p live m r (bias + coreAMD64EvalScriptBase) sp low fs err canary
      data program.length)
    (object : Numeric.Outside live low (r 7) (r 6) 32)
    (runtime : Sequence.Runtime p live response bias fn sp low fs err canary ret data stop r f m
      program tokens)
    (cleanup : Cleanup p live response bias fn sp low fs data stop program
      ⟨bias + coreAMD64EvalScriptBase, r, f, m, fs⟩)
    (run : History p live response bias fn sp low fs data stop program
      ⟨bias + coreAMD64EvalScriptBase, r, f, m, fs⟩ h)
    (state : Current p live r m (bias + coreAMD64EvalScriptBase) low sp fs err ret stop h)
    (exit : ExitFrame p heap (bias + coreAMD64EvalScriptBase) sp fs ret err r)
    (pending : h.rest = op :: tail)
    (remaining : Suffix data program h.cursor (op :: tail))
    (parse : Script.Token.read op tail = some (token, rest))
    (pos : 0 < token.data.length) (bound : token.data.length ≤ 520)
    (depth : h.items.length = 1000) :
    let base := bias + coreAMD64EvalScriptBase
    let cursor := h.cursor + word token.byteSize
    ∃ array count ptr back,
      Reached p live response bias fn sp low fs data stop program ⟨base, r, f, m, fs⟩
        array count (h.items ++ [(ptr, token.data)]) cursor rest back ∧
      Returns p back (Failed p live r sp low fs err ret array count
        (h.items ++ [(ptr, token.data)]) cursor m) := by
  obtain ⟨buf, s, loaded, read⟩ :=
    state.load prog env object runtime run remaining pending parse
  have next : Inputs p live s.mem r (bias + coreAMD64EvalScriptBase) sp low fs err canary
      data program.length := by
    simpa [word] using read.1.frame.inputs prog env
      (show 0 + program.length ≤ program.length by omega)
  have calls := runtime.insert _ _ _ _ _ _ _ run pending parse loaded read next
  obtain ⟨array, count, ptr, t, via, ready, point, _⟩ :=
    place read.1 prog next parse read.2.1 read.2.2 depth.le ⟨pos, bound, le_max_right ..⟩ calls
  rw [depth] at ready point
  have text := point.frame.mapped prog.ready.text prog.ready.exec env.reserved.image
  obtain ⟨u, check, reached, cur, last⟩ := limit point ready text prog.ready.exec
  have failed : Trigger p live response bias fn sp low fs data stop program
      ⟨bias + coreAMD64EvalScriptBase, r, f, m, fs⟩ array count (h.items ++ [(ptr, token.data)])
      buf (max h.cap token.data.length) (h.cursor + word token.byteSize) rest u :=
    ⟨h, op, tail, token, s, ptr, t, run, depth, pending, parse, loaded, rfl, via, rfl,
      rfl, point.site, check, reached.site⟩
  obtain ⟨reader, scratch⟩ := reached.storage.free env.copy.frame
  obtain ⟨back, release, done⟩ := finish env prog.ready.text exit reached
    (by simp [depth]) cur last (cleanup _ _ _ _ _ _ _ _ failed reader scratch)
  exact ⟨array, count, ptr, back, ⟨buf, _, u, failed, release⟩, done⟩

end Excess

end BtcLean.Impl.ISA.X86.Eval.Payload
