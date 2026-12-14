import BtcLean.Impl.ISA.X86.VerifySplitEntry
import BtcLean.Impl.ISA.X86.EvalSplitReturn

/-!
  # A full one-item stack at the second x86-64 EvalScript

  The caller keeps the interpreter scratch and execution record
  outside the first payload and its one-slot array. The new
  reader protects both while obtaining its own allocation.

  Checked claims:
  * The single earlier payload gives a full, owned one-slot stack.
  * The locking interpreter appends the new item and returns the
    two payloads in chronological order.
-/

namespace BtcLean.Impl.ISA.X86.Verify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {base bias sp low fs canary move fresh ptr buf data stop : Word}
  {live remaining : Word → Prop} {response : State → Option State} {s t u : State}
  {op : UInt8} {tail bytes : List UInt8} {token : Script.Token}

open Eval.Payload
open StackItems (Owned)

variable {payload : List UInt8} {ret array address : Word}

/-- The allocation and header from the unlocking call give the
existing stack and protected caller bounds required by the reader. -/
theorem SplitReady.prior
    (h : SplitReady p live bias sp low fs canary ret data stop r m fresh ptr payload bytes s)
    (frame : Span live sp 2640) (scratch : Span live low 136)
    (pos : 0 < payload.length) :
    Split.Prior p live s.mem s.regs low (r 9) fresh 1 [(ptr, payload)] := by
  have old := h.passed
  obtain ⟨_, _, _, _, _, dst, _, _, _, _, record, _⟩ := old.call
  refine ⟨by simp, le_rfl, ⟨?_, ?_⟩, ?_, scratch, ?_, h.outside⟩
  · intro i hi
    obtain rfl : i = 0 := by simpa using hi
    simpa [word] using old.payload
  · have first : Owned live (GetOp.UserPermit p.readable) (GetOp.UserPermit p.writable) [] :=
      Owned.nil
    apply first.appendWithArray (n := 24) pos
    · rw [StackItems.withItems_nil]
      exact old.array
    rw [StackItems.withItems_nil]
    exact old.storage
  · rw [dst]
    exact old.header
  rw [record]
  exact frame.field 2304 40 (by decide)

/-- The locking call reads and appends a nonempty data push,
releases both the inherited one-slot array and its own reader and
returns to +523 with the two items in order. -/
def SplitPushed (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (bias move sp low fs err fresh ptr array address : Word)
    (payload bytes : List UInt8) (s t : State) : Prop :=
  (∃ back last, Split.Calls p live response bias move sp low fs (s.regs 7)
    fresh [(ptr, payload)] array address bytes s back ∧
    CheckedTrace p back last ∧ firstDecode (parcels last.mem last.pc) 15 = some (.ret, 1) ∧
    CheckedStep p last t) ∧
  Sequence.Success p live s.regs sp low fs err (bias + coreAMD64VerifyScriptBase + 523)
    array 2 [(ptr, payload), (address, bytes)] s.mem t

/-- One data push in the locking script extends the represented
stack of the unlocking call through the actual interpreter return. -/
theorem SplitReady.push
    (h : SplitReady p live bias sp low fs canary ret data stop r m fresh ptr payload
      (op :: tail) s)
    (frame : Span live sp 2640) (scratch : Span live low 136)
    (nonempty : 0 < payload.length)
    (parse : Script.Token.read op tail = some (token, []))
    (pos : 0 < token.data.length) (bound : token.data.length ≤ 520)
    (runtime : Split.Runtime p live response bias move sp low fs (r 9)
      (bias + coreAMD64VerifyScriptBase + 523) data stop fresh [(ptr, payload)]
      s.regs s.flags s.mem token) :
    ∃ array address t, SplitPushed p live response bias move sp low fs (r 9)
      fresh ptr array address payload token.data s t := by
  obtain ⟨array, address, back, calls, last, t, trace, retOp, step, success⟩ :=
    Split.returns_full h.program h.inputs (h.prior frame scratch nonempty)
      (Spend.payloadLength parse bound) h.policy parse pos bound (by simp) runtime
  rw [h.state] at calls
  exact ⟨array, address, t, ⟨back, last, calls, trace, retOp, step⟩, success⟩

end BtcLean.Impl.ISA.X86.Verify
