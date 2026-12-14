import BtcLean.Impl.ISA.X86.EvalPayloadPairReturn

/-!
  # The second x86-64 stack insertion from interpreter entry

  The runtime answers only the reached calls. The checked path
  runs through the old array release and the second copy helper RET.
  The remaining suffix may be empty.

  Checked claims:
  * The main stack holds both exact pushes in order at depth two.
  * The reader retains its capacity and points past the second push.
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

open StackCopy (GrowthRuntime)

/-- The two reader calls and two insertions return to EvalScript,
leaving the second payload on top, the reader up to date, and
the caller positioned at the next limit check. -/
theorem secondReturned {other : Script.Token}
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
        1 other.data.length u)
    (retire : Retire p live response bias fn sp low fs err canary ret data stop r f m
      (op :: tail).length token (next :: rest) other) :
    let base := bias + coreAMD64EvalScriptBase
    let cursor := data + word token.byteSize
    let cap := max token.data.length other.data.length
    ∃ buf fresh ptr dest t u array address w,
      let extra := appending live fresh ptr dest token.data.length cap
      ReachedAppend p live response base fn sp low fs cursor stop buf fresh ptr dest
        token.data.length other.data.length (next :: rest) ⟨base, r, f, m, fs⟩ t ∧
      CheckedTrace p t u ∧ AppendCall base sp low fs (r 7) (r 6) (fresh + 24) t.mem u ∧
      ViaAppend p live response (bias + coreAMD64StackCopyBase) fn low fresh ptr dest
        array address token.data.length other.data.length cap u w ∧
      DataAllocation live p ptr token.data.length ∧
      DataAllocation (withBuffer live ptr token.data.length) p dest cap ∧
      DataAllocation extra p array 48 ∧
      DataAllocation (withBuffer extra array 48) p address other.data.length ∧
      Installed p live base sp low fs err ret stop cursor dest ptr array address cap r
        token.data other m w ∧
      EndAt w.mem (r 6) stop ∧ ScriptRange w.mem (cursor + word other.byteSize) stop suffix ∧
      ∃ heap, ExitFrame p heap base sp fs ret err r := by
  obtain ⟨buf, fresh, ptr, dest, t, u, array, address, v, reached, trace, call, site,
      path, alloc, storage, moved, _⟩ :=
    secondGrowth prog env empty apart object small off parse pos size nextRead nonempty limit
      runtime allocations lib replace grow
  obtain ⟨_, _, _, _, _, _, _, initial, first, _⟩ := id reached
  obtain ⟨w, run, post⟩ :=
    site.retire call prog.ready.exec prog.access initial first path alloc storage moved
      (retire _ _ _ _ _ _ reached trace call site)
  have firstData : DataAllocation live p ptr token.data.length :=
    freshPrior first (fun _ h => .inl (.inl h))
  have installed := site.installed call prog.ready.exec prog.reader.exec firstData
    (le_max_right _ _) post
  obtain ⟨last, view⟩ := installed.remaining prog env object parse nextRead
  obtain ⟨_, _, _, _, heap, _, _, exit, _⟩ :=
    firstWithCounters prog env small parse pos runtime
  exact ⟨buf, fresh, ptr, dest, t, u, array, address, w, reached, trace, call, run, firstData,
    freshPrior site.2.2.2.2.2.2.2.1 (fun _ h => h.imp_left .inl), alloc, storage,
    installed, last, view, heap, exit⟩

end BtcLean.Impl.ISA.X86.Eval.Payload
