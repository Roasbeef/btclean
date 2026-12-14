import BtcLean.Impl.ISA.X86.EvalPayloadAgain

/-!
  # Two linked x86-64 reader calls across insertion

  The first push allocates the reader vector and the caller's first
  stack element. Only a larger second payload needs another allocation.

  Checked claims:
  * The second return checks its link and restores the loop fields.
  * Capacity is the greater of the two payload lengths.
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


variable {next : UInt8} {cursor old : Word} {cap : Nat}
  {loop call : State} {suffix : List UInt8}

/-- Only a reached second reader with insufficient capacity needs
a new runtime response. The first item and its data remain live. -/
def Replacement (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (base fn sp low fs cursor stop : Word) (cap : Nat) (suffix : List UInt8) (start : State) :
    Prop :=
  cap < (Output.payload suffix).length → ∀ buf fresh ptr entry copied loop call,
    Allocated p live response base sp low buf cap start entry →
    Insertion p live response base fn low buf fresh ptr cap entry copied →
    DataAllocation live p buf cap →
    StackMove.Allocation (withBuffer live buf cap) p fresh →
    DataAllocation (withHeader (withBuffer live buf cap) fresh) p ptr cap →
    CheckedTrace p copied loop → loop.pc = base + 490 →
    CheckedTrace p loop call → SecondCall base sp fs cursor stop buf cap suffix loop call →
    Growth p (withStack live fresh ptr cap) response base sp low buf cap call

/-- From interpreter entry, a nonempty first push and any nonempty
suffix reach the second reader's checked return. The original item,
caller state and the token result are retained for dispatch. -/
theorem second
    (prog : Program p m (bias + coreAMD64EvalScriptBase) sp fs err canary ret r data stop
      (op :: tail))
    (env : Inputs p live m r (bias + coreAMD64EvalScriptBase) sp low fs err canary data
      (op :: tail).length)
    (empty : Output.Header m (r 7) 0 0 0) (apart : Eval.Outside err (r 9) (r 7) 24)
    (object : Numeric.Outside live low (r 7) (r 6) 32)
    (small : (op :: tail).length ≤ 10000) (off : (r 2).truncate 32 &&& 64 = 0)
    (parse : Script.Token.read op tail = some (token, next :: rest))
    (pos : 0 < token.data.length) (size : token.data.length ≤ 520)
    (runtime : Runtime p live response (bias + coreAMD64EvalScriptBase) sp low
      ⟨bias + coreAMD64EvalScriptBase, r, f, m, fs⟩)
    (allocations : Allocations p live response (bias + coreAMD64EvalScriptBase) sp low
      token.data.length ⟨bias + coreAMD64EvalScriptBase, r, f, m, fs⟩)
    (lib : Library p live response bias fn sp low err r m token.data.length)
    (replace : Replacement p live response (bias + coreAMD64EvalScriptBase) fn sp low fs
      (data + word token.byteSize) stop token.data.length (next :: rest)
      ⟨bias + coreAMD64EvalScriptBase, r, f, m, fs⟩) :
    let base := bias + coreAMD64EvalScriptBase
    let cursor := data + word token.byteSize
    let n := (Output.payload (next :: rest)).length
    ∃ buf fresh ptr entry copied loop call dest t,
      Allocated p live response base sp low buf token.data.length
        ⟨base, r, f, m, fs⟩ entry ∧
      Insertion p live response base fn low buf fresh ptr token.data.length entry copied ∧
      DataAllocation live p buf token.data.length ∧
      StackMove.Allocation (withBuffer live buf token.data.length) p fresh ∧
      DataAllocation (withHeader (withBuffer live buf token.data.length) fresh)
        p ptr token.data.length ∧
      CheckedTrace p copied loop ∧
      Following p live base sp low fs err ret cursor stop buf fresh ptr r token.data m loop ∧
      ScriptRange loop.mem cursor stop (next :: rest) ∧ EndAt loop.mem (r 6) stop ∧
      CheckedTrace p loop call ∧
      SecondCall base sp fs cursor stop buf token.data.length (next :: rest) loop call ∧
      SecondPath p (withStack live fresh ptr token.data.length) response base sp low
        buf token.data.length dest n call t ∧
      ReadBack p live base sp low fs err ret cursor stop dest fresh ptr
        (max token.data.length n) r token.data (next :: rest) m t := by
  obtain ⟨buf, fresh, ptr, entry, copied, loop, call, first, calls, reader, alloc, storage,
      trace, state, view, endAt, invoke, args⟩ :=
    secondReader prog env empty apart object small off parse pos size runtime allocations lib
  have growth := fun large => replace large buf fresh ptr entry copied loop call first calls
    reader alloc storage trace state.1 invoke args
  unfold Allocated at first
  have mapped {a : Word} {code : Array (BitVec 8)}
      (text : Mapped a code m) (ex : UserSpan p.executable a code.size)
      (span : Span live a code.size) : Mapped a code loop.mem :=
    preserve trace (calls.mapped (first.mapped text ex (env.liveText span ex)) ex span) ex
  have frame := state.2.2.2.1
  have key := env.copy.key
  have safe := prog.caller.2.1
  have same := (frame.prior _ _ ⟨key.1, key.2.2.2⟩ safe).trans
    (pending_read m prog.caller.2.2.1)
  have len := (Script.Token.read_consumes parse).2.2.2
  have fits : token.byteSize + (next :: rest).length ≤ (op :: tail).length := by omega
  have child := env.forNext mapped same fits
  have nextReader := (frame.suffix prog env object parse
    (mapped prog.reader.code prog.reader.exec env.reader)).2.2
  obtain ⟨dest, t, route, done⟩ :=
    state.readSecond args invoke child nextReader view prog.access prog.write
      (prog.script.1.field _ _ fits) safe (prog.ready.exec.2 533 (by decide +kernel)).1
      reader alloc storage growth
  exact ⟨buf, fresh, ptr, entry, copied, loop, call, dest, t, first, calls, reader, alloc,
    storage, trace, state, view, endAt, invoke, args, route, done⟩

end BtcLean.Impl.ISA.X86.Eval.Payload
