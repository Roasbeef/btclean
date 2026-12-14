import BtcLean.Impl.ISA.X86.EvalPayloadPairCalls

/-!
  # Two complete pushes from x86-64 EvalScript entry to return

  A null main stack grows to one slot and then two. The reader
  may reuse its first allocation or replace it. Both branches
  retire the old singleton array before freeing the reader.

  Checked claims:
  * A single responder connects both reader calls, both insertions,
    the linked releases and the checked interpreter RET.
  * The caller receives true with the two exact copied payloads in
    the order given by the independent base evaluator.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Payload

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open StackCopy (DataAllocation afterMove)

set_option maxRecDepth 65536

variable {live : Word → Prop} {p : Permissions} {m heap out : Memory} {f : Flags}
  {r regs : Nat → Word} {base bias fn sp low fs err ret data stop canary cursor a : Word}
  {buf fresh ptr dest array address : Word} {op next : UInt8} {token item : Script.Token}
  {tail rest bytes payload : List UInt8} {n k j cap : Nat} {s t u v w : State}
  {response : State → Option State}

open StackCopy (GrowthRuntime)

/-- With MINIMALDATA off, a script consisting of two nonempty data
pushes returns true to the original caller. The main stack owns both
payloads in push order, and the independent evaluator lists the top
item first. The reader is released at the larger payload length. -/
theorem returns_pair
    (prog : Program p m (bias + coreAMD64EvalScriptBase) sp fs err canary ret r data stop
      (op :: tail))
    (env : Inputs p live m r (bias + coreAMD64EvalScriptBase) sp low fs err canary data
      (op :: tail).length)
    (empty : Output.Header m (r 7) 0 0 0) (apart : Eval.Outside err (r 9) (r 7) 24)
    (object : Numeric.Outside live low (r 7) (r 6) 32)
    (small : (op :: tail).length ≤ 10000) (off : (r 2).truncate 32 &&& 64 = 0)
    (parse : Script.Token.read op tail = some (token, next :: rest))
    (pos : 0 < token.data.length) (size : token.data.length ≤ 520)
    (nextRead : Script.Token.read next rest = some (item, []))
    (nonempty : 0 < item.data.length) (limit : item.data.length ≤ 520)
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
        (data + word token.byteSize) stop buf fresh ptr dest token.data.length item.data.length
        (next :: rest) ⟨bias + coreAMD64EvalScriptBase, r, f, m, fs⟩ t →
      CheckedTrace p t u → AppendCall (bias + coreAMD64EvalScriptBase) sp low fs
        (r 7) (r 6) (fresh + 24) t.mem u →
      AtAppend p live (bias + coreAMD64EvalScriptBase) sp low fs err canary ret data stop
        (data + word token.byteSize) dest fresh ptr (op :: tail).length
        (max token.data.length item.data.length) r token.data item m u →
      GrowthRuntime p (appending live fresh ptr dest token.data.length
        (max token.data.length item.data.length)) response bias fn (low + 16)
        1 item.data.length u)
    (retire : Retire p live response bias fn sp low fs err canary ret data stop r f m
      (op :: tail).length token (next :: rest) item)
    (cleanup : PairCleanup p live response bias fn sp low fs (data + word token.byteSize) stop
      token.data.length item.data.length (next :: rest)
      ⟨bias + coreAMD64EvalScriptBase, r, f, m, fs⟩) :
    let base := bias + coreAMD64EvalScriptBase
    let cursor := data + word token.byteSize
    let n := token.data.length
    let k := item.data.length
    (∀ flags checker, Script.eval flags .base checker 0 (op :: tail) [] =
      .ok [item.data, token.data]) ∧
    ∃ ptr dest array address w back,
      ReachedPair p live response bias fn sp low fs cursor stop ptr dest array address
        n k (next :: rest) ⟨base, r, f, m, fs⟩ w ∧
      ViaDelete p (retainedPair live low ptr array address n k) response base sp dest
        (max n k) w back ∧
      Returns p back (PairSuccess live r sp low fs err ret ptr array address token.data
        item.data m) := by
  obtain ⟨buf, fresh, ptr, dest, t, u, array, address, w, reached, steps, call, via,
    first, reader, larger, second, state, _, restView, heap, frame⟩ :=
    secondReturned prog env empty apart object small off parse pos size nextRead nonempty limit
      runtime allocations lib replace grow retire
  have path : ReachedPair p live response bias fn sp low fs (data + word token.byteSize) stop
      ptr dest array address token.data.length item.data.length (next :: rest)
      ⟨bias + coreAMD64EvalScriptBase, r, f, m, fs⟩ w :=
    ⟨buf, fresh, t, u, reached, steps, call, via, first, reader, larger, second⟩
  obtain ⟨arrayBlock, payload⟩ := pairAllocations larger second
  have child : Span live (low + 16) 112 := by
    simpa using env.copy.frame.field 0 112 (by decide)
  have free := (pairStorage child first reader arrayBlock payload).2.2.2
  obtain ⟨back, release, returned⟩ :=
    state.finish env frame (restView.empty.mpr rfl).symm first reader arrayBlock payload
      (cleanup _ _ _ _ _ path free (pairFreeFrame _ _ _ _ _ child))
  refine ⟨?_, ptr, dest, array, address, w, back, path, release, returned⟩
  intro flags checker
  obtain ⟨_, _, _, _, _, done⟩ := returned
  exact (done.refines parse nextRead small pos size nonempty limit flags checker).1

end BtcLean.Impl.ISA.X86.Eval.Payload
