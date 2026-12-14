import BtcLean.Impl.ISA.X86.EvalPayloadAppendFrame

/-!
  # From x86-64 EvalScript entry to the second data insertion

  For two complete nonempty pushes the interpreter takes the copy
  branch twice, with an arbitrary suffix still to execute. The second
  call starts with a full singleton stack.

  Checked claims:
  * Checked execution reaches the second linked copy helper.
  * Both payloads survive, as do the caller frame and remaining script.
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

/-- For a script starting with two complete pushes, the original call
and reader contracts suffice to reach the next insertion. The result
stops at the helper's entry before the stack grows. -/
theorem secondInsertion {other : Script.Token}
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
      ⟨bias + coreAMD64EvalScriptBase, r, f, m, fs⟩) :
    let base := bias + coreAMD64EvalScriptBase
    let cursor := data + word token.byteSize
    let n := other.data.length
    ∃ buf fresh ptr entry copied loop call dest t u,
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
        (max token.data.length n) r token.data (next :: rest) m t ∧
      CheckedTrace p t u ∧ AppendCall base sp low fs (r 7) (r 6) (fresh + 24) t.mem u ∧
      AtAppend p live base sp low fs err canary ret data stop cursor dest fresh ptr
        (op :: tail).length (max token.data.length n) r token.data other m u ∧
      EndAt u.mem (r 6) stop ∧ ScriptRange u.mem (cursor + word other.byteSize) stop suffix := by
  obtain ⟨buf, fresh, ptr, entry, copied, loop, call, dest, t, first, calls, reader,
      alloc, storage, trace, state, view, endAt, invoke, args, run, back⟩ :=
    second prog env empty apart object small off parse pos size runtime allocations lib replace
  obtain ⟨restored, image, getOp⟩ := back.restore prog env first calls trace invoke run
  obtain ⟨_, u, path, site⟩ :=
    back.appendCall restored image prog.ready.exec prog.access off nextRead nonempty limit
  have payload : Output.payload (next :: rest) = other.data := by
    rw [Output.payload, Scan.read, nextRead]
  rw [payload] at back run
  have frame := back.atAppend restored image prog.ready.exec getOp prog.reader.exec
    prog.caller.2.1 reader alloc storage nextRead (le_max_right _ _) path site
  obtain ⟨_, _, now, saved, _⟩ := id frame
  obtain ⟨last, remaining, _⟩ := saved.suffix prog env object parse now
  refine ⟨buf, fresh, ptr, entry, copied, loop, call, dest, t, u, first, calls, reader,
    alloc, storage, trace, state, view, endAt, invoke, args, run, back, path, site, frame, last, ?_⟩
  obtain ⟨_, _, drop, count⟩ := Script.Token.read_consumes nextRead
  rw [drop]
  exact remaining.drop (by omega)

end BtcLean.Impl.ISA.X86.Eval.Payload
