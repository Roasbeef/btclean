import BtcLean.Impl.ISA.X86.EvalPayloadPair

/-!
  # Two copied pushes in the x86-64 interpreter

  The second insertion needs a new array and a new byte buffer,
  after the second reader has either reused its temporary buffer
  or replaced it. This prefix ends before deleting the old array.

  Checked claims:
  * The trace from entry reaches two exact items in the new array.
  * The original stack remains installed and the suffix is unchanged.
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


variable {next : UInt8} {cursor old dest : Word} {cap : Nat}
  {loop invoke : State} {suffix : List UInt8}

open StackCopy (BeforeRelease ViaGrowth GrowthRuntime)

/-- The two checked reader calls, first insertion and second read
return belong to the same run with one response function. -/
def ReachedAppend (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (base fn sp low fs cursor stop buf fresh ptr dest : Word) (n k : Nat)
    (suffix : List UInt8) (s t : State) : Prop :=
  ∃ entry copied loop call,
    Allocated p live response base sp low buf n s entry ∧
    Insertion p live response base fn low buf fresh ptr n entry copied ∧
    DataAllocation live p buf n ∧ StackMove.Allocation (withBuffer live buf n) p fresh ∧
    DataAllocation (withHeader (withBuffer live buf n) fresh) p ptr n ∧
    CheckedTrace p copied loop ∧ loop.pc = base + 490 ∧ CheckedTrace p loop call ∧
    SecondCall base sp fs cursor stop buf n suffix loop call ∧
    SecondPath p (withStack live fresh ptr n) response base sp low buf n dest k call t

/-- For a program starting with two complete nonempty pushes the
interpreter copies both items into a new two-element array. The
cursor names the remaining script. The original singleton is still
installed and the interpreter has not yet resumed from the helper. -/
theorem secondGrowth {other : Script.Token}
    (prog : Program p m (bias + coreAMD64EvalScriptBase) sp fs err canary ret r data stop
      (op :: tail))
    (env : Inputs p live m r (bias + coreAMD64EvalScriptBase) sp low fs err canary data
      (op :: tail).length)
    (empty : Output.Header m (r 7) 0 0 0) (apart : Eval.Outside err (r 9) (r 7) 24)
    (object : Numeric.Outside live low (r 7) (r 6) 32)
    (small : (op :: tail).length ≤ 10000) (off : (r 2).truncate 32 &&& 64 = 0)
    (parse : Script.Token.read op tail = some (token, next :: rest))
    (pos : 0 < token.data.length) (size : token.data.length ≤ 520)
    (nextRead : Script.Token.read next rest = some (other, suffix))
    (nonempty : 0 < other.data.length) (limit : other.data.length ≤ 520)
    (runtime : Runtime p live response (bias + coreAMD64EvalScriptBase) sp low
      ⟨bias + coreAMD64EvalScriptBase, r, f, m, fs⟩)
    (allocations : Allocations p live response (bias + coreAMD64EvalScriptBase) sp low
      token.data.length ⟨bias + coreAMD64EvalScriptBase, r, f, m, fs⟩)
    (lib : Library p live response bias fn sp low err r m token.data.length)
    (replace : Replacement p live response (bias + coreAMD64EvalScriptBase) fn sp low fs
      (data + word token.byteSize) stop token.data.length (next :: rest)
      ⟨bias + coreAMD64EvalScriptBase, r, f, m, fs⟩)
    (grow : ∀ buf fresh ptr dest t u,
      ReachedAppend p live response (bias + coreAMD64EvalScriptBase) fn sp low fs
        (data + word token.byteSize) stop buf fresh ptr dest token.data.length other.data.length
        (next :: rest) ⟨bias + coreAMD64EvalScriptBase, r, f, m, fs⟩ t →
      CheckedTrace p t u → AppendCall (bias + coreAMD64EvalScriptBase) sp low fs
        (r 7) (r 6) (fresh + 24) t.mem u →
      AtAppend p live (bias + coreAMD64EvalScriptBase) sp low fs err canary ret data stop
        (data + word token.byteSize) dest fresh ptr (op :: tail).length
        (max token.data.length other.data.length) r token.data other m u →
      GrowthRuntime p (appending live fresh ptr dest token.data.length
        (max token.data.length other.data.length)) response bias fn (low + 16)
        1 other.data.length u) :
    let base := bias + coreAMD64EvalScriptBase
    let cursor := data + word token.byteSize
    let cap := max token.data.length other.data.length
    ∃ buf fresh ptr dest t u array address v,
      let extra := appending live fresh ptr dest token.data.length cap
      ReachedAppend p live response base fn sp low fs cursor stop buf fresh ptr dest
        token.data.length other.data.length (next :: rest) ⟨base, r, f, m, fs⟩ t ∧
      CheckedTrace p t u ∧ AppendCall base sp low fs (r 7) (r 6) (fresh + 24) t.mem u ∧
      AtAppend p live base sp low fs err canary ret data stop cursor dest fresh ptr
        (op :: tail).length cap r token.data other m u ∧
      ViaGrowth p extra response (bias + coreAMD64StackCopyBase) fn
        (low + 16) dest array address 1 other.data.length u v ∧
      DataAllocation extra p array 48 ∧
      DataAllocation (withBuffer extra array 48) p address other.data.length ∧
      BeforeRelease extra (bias + coreAMD64StackCopyBase) (low + 16) fs canary fresh
        array address 1 u.regs u.mem other.data v ∧
      Pair p live sp low fs err ret stop cursor dest fresh ptr array address cap r token.data
        other m v.mem ∧ readLE v.mem (u.regs 4) 8 = base + 1094 + 1017 ∧
      EndAt v.mem (r 6) stop ∧ ScriptRange v.mem (cursor + word other.byteSize) stop suffix := by
  obtain ⟨buf, fresh, ptr, entry, copied, loop, call, dest, t, u, first, calls, reader, alloc,
      storage, trace, state, _, _, invoke, args, run, _, path, site, frame, _⟩ :=
    secondInsertion prog env empty apart object small off parse pos size nextRead nonempty limit
      runtime allocations lib replace
  have linked : ReachedAppend p live response (bias + coreAMD64EvalScriptBase) fn sp low fs
      (data + word token.byteSize) stop buf fresh ptr dest token.data.length other.data.length
      (next :: rest) ⟨bias + coreAMD64EvalScriptBase, r, f, m, fs⟩ t :=
    ⟨entry, copied, loop, call, first, calls, reader, alloc, storage, trace, state.1,
      invoke, args, run⟩
  obtain ⟨array, address, v, steps, grown, dataBlock, moved⟩ :=
    frame.grow site prog.access prog.caller.2.1 reader alloc storage (le_max_right _ _)
      nonempty limit (grow _ _ _ _ _ _ linked path site frame)
  obtain ⟨pair, link⟩ := frame.pair site prog.caller.2.1 reader alloc storage
    (le_max_right _ _) moved
  have image := moved.2.2.2.1.1.mapped
    (env.reader.mono fun _ h => .inl (.inl (.inl h)))
    (Output.narrow (textAway env.copy.write prog.reader.exec) (by decide)) frame.2.2.1
  obtain ⟨last, remaining, _⟩ := pair.1.suffix prog env object parse image
  refine ⟨buf, fresh, ptr, dest, t, u, array, address, v, linked, path, site, frame,
    steps, grown, dataBlock, moved, pair, link, last, ?_⟩
  obtain ⟨_, _, drop, count⟩ := Script.Token.read_consumes nextRead
  rw [drop]
  exact remaining.drop (by omega)

end BtcLean.Impl.ISA.X86.Eval.Payload
