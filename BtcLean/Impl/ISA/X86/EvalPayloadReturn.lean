import BtcLean.Impl.ISA.Spend.Payload
import BtcLean.Impl.ISA.X86.EvalPayloadResume
import BtcLean.Impl.ISA.X86.EvalPayloadInsert

/-!
  # One nonempty push in the linked x86-64 interpreter

  The reader allocates its own storage. Stack insertion allocates
  both the element and its contents. The interpreter releases the
  reader buffer after reporting success.

  Checked claims:
  * Every direct or prefixed push of 1 to 520 bytes has a checked
    path with three allocations, a length-dependent copy and a release.
  * The checked RET exposes the exact stack produced by Script.eval.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Payload

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Scan (Framed)
open GetOp (newPC deletePC UserPermit)
open Numeric (LiveExit)

set_option maxRecDepth 65536

variable {live : Word → Prop} {p : Permissions} {m heap out : Memory} {f : Flags}
  {r regs : Nat → Word} {base sp low fs err ret data stop canary buf a : Word}
  {op : UInt8} {tail rest : List UInt8} {token : Script.Token} {n k : Nat}
  {s t u : State} {response : State → Option State}

variable {ptr bias fn fresh : Word} {bytes : List UInt8}

open StackCopy (DataAllocation withHeader)
open Numeric (pushLink pushLink_read)

/-- Both stack allocations require responses only after the reader
has acquired its live buffer and reached the linked helper. -/
def Allocations (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (base sp low : Word) (n : Nat) (start : State) : Prop :=
  ∀ buf s, Allocated p live response base sp low buf n start s →
    s.pc = base + 1094 + -0x677e6 → DataAllocation live p buf n →
    StackCopy.Runtime p (withBuffer live buf n) response (base + 1094 + -0x677e6) (low + 16) s ∧
      StackCopy.DataRuntime p (withBuffer live buf n) response
        (base + 1094 + -0x677e6) (low + 16) n s

/-- The runtime releases the exact reader allocation after insertion.
The reader buffer and the retired helper frame may both change. -/
def Cleanup (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (base fn sp low : Word) (n : Nat) (start : State) : Prop :=
  ∀ buf fresh ptr s t, Allocated p live response base sp low buf n start s →
    Insertion p live response base fn low buf fresh ptr n s t →
    DataAllocation live p buf n →
    StackMove.Allocation (withBuffer live buf n) p fresh →
    DataAllocation (withHeader (withBuffer live buf n) fresh) p ptr n →
    Span (fun a => ¬retained live low fresh ptr n a) buf n →
    Span (fun a => ¬retained live low fresh ptr n a) (low + 16) 112 →
    Releases p (retained live low fresh ptr n) response base sp buf n t

/-- The complete path through the delete response records the reader
allocation, both stack allocations, the copy and the helper RET. -/
def Calls (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (base fn sp low buf fresh ptr : Word) (n : Nat) (s t : State) : Prop :=
  ∃ entry copied, Allocated p live response base sp low buf n s entry ∧
    Insertion p live response base fn low buf fresh ptr n entry copied ∧
    ViaDelete p (retained live low fresh ptr n) response base sp buf n copied t

/-- From a null stack and with MINIMALDATA off, the linked base
interpreter executes a single complete nonempty push. It returns
true with an independently allocated copy of the actual token data. -/
theorem returns_single
    (prog : Program p m (bias + coreAMD64EvalScriptBase) sp fs err canary ret r data stop
      (op :: tail))
    (env : Inputs p live m r (bias + coreAMD64EvalScriptBase) sp low fs err canary data
      (op :: tail).length)
    (empty : Output.Header m (r 7) 0 0 0) (apart : Eval.Outside err (r 9) (r 7) 24)
    (small : (op :: tail).length ≤ 10000) (off : (r 2).truncate 32 &&& 64 = 0)
    (parse : Script.Token.read op tail = some (token, []))
    (pos : 0 < token.data.length) (size : token.data.length ≤ 520)
    (runtime : Runtime p live response (bias + coreAMD64EvalScriptBase) sp low
      ⟨bias + coreAMD64EvalScriptBase, r, f, m, fs⟩)
    (allocations : Allocations p live response (bias + coreAMD64EvalScriptBase) sp low
      token.data.length ⟨bias + coreAMD64EvalScriptBase, r, f, m, fs⟩)
    (lib : Library p live response bias fn sp low err r m token.data.length)
    (cleanup : Cleanup p live response (bias + coreAMD64EvalScriptBase) fn sp low
      token.data.length ⟨bias + coreAMD64EvalScriptBase, r, f, m, fs⟩) :
    ∃ buf fresh ptr back,
      Calls p live response (bias + coreAMD64EvalScriptBase) fn sp low buf fresh ptr
        token.data.length ⟨bias + coreAMD64EvalScriptBase, r, f, m, fs⟩ back ∧
      StackMove.Allocation live p fresh ∧ DataAllocation (withHeader live fresh) p ptr
        token.data.length ∧
      Returns p back (Success live r sp low fs err ret fresh ptr token.data m) := by
  obtain ⟨buf, ⟨pc, regs, flags, mem, seg⟩, first, state⟩ :=
    ready prog env empty apart small off parse pos size runtime
  have loc := state.1
  have thread := state.2.1
  dsimp only at loc thread
  subst pc seg
  have setup := state
  obtain ⟨_, _, _, _, _, _, dst, _, _, _, _, _, _, _, nulls, reader, payload,
    inputs, heap, frame, exit, kept⟩ := setup
  obtain ⟨header, bytes⟩ := allocations _ _ first rfl reader
  have bulk := lib.after first env frame kept reader
  obtain ⟨fresh, ptr, t, calls, alloc, storage, filled⟩ :=
    insert inputs (dst.symm ▸ nulls) payload reader pos size header bytes bulk
  have endAt : data + word token.byteSize = stop := by
    have count := (Script.Token.read_consumes parse).2.2.2
    rw [List.length_nil, Nat.add_zero] at count
    rw [count, ← prog.view.distance, BitVec.add_comm, BitVec.sub_add_cancel]
  have child : Span live (low + 16) 112 :=
    by simpa using env.copy.frame.field 0 112 (by decide)
  have release := cleanup _ _ _ _ _ first calls reader alloc storage
    (freeReader alloc storage reader) (freeFrame alloc storage child)
  obtain ⟨back, via, ret⟩ := resume env prog.ready.text endAt first state
    calls alloc storage filled release
  exact ⟨buf, fresh, ptr, back, ⟨_, _, first, calls, via⟩, freshPrior alloc (fun _ h => .inl h),
    freshPrior storage (fun _ h => h.imp_left .inl), ret⟩

open BtcLean.Script

/-- The independent base evaluator returns precisely the stack encoded
by the successful interpreter return. -/
theorem Success.refines
    (ok : Success live r sp low fs err ret fresh ptr token.data m t)
    (parse : Token.read op tail = some (token, []))
    (small : (op :: tail).length ≤ 10000)
    (pos : 0 < token.data.length) (size : token.data.length ≤ 520)
    (flags : Script.Flags) (checker : SignatureChecker) :
    Script.eval flags .base checker 0 (op :: tail) [] = .ok [token.data] ∧
      Output.Header t.mem (r 7) fresh (fresh + 24) (fresh + 24) ∧
      Output.Holds t.mem fresh ptr (ptr + word token.data.length) token.data :=
  ⟨Spend.eval_payload flags checker parse small pos size, ok.2.2.2.2.1, ok.2.2.2.2.2.1⟩

end BtcLean.Impl.ISA.X86.Eval.Payload
