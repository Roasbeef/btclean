import BtcLean.Impl.ISA.X86.EvalPayloadSequencePlace

/-!
  # One more checked x86-64 push below the stack limit

  The reader can replace its buffer independently of whether the main
  stack has space. Both insertion paths use the same checked depth test.

  Checked claims:
  * With fewer than 1,000 previous items the new item passes the test.
  * The new history extends the original path and advances by the exact
    encoded token size, preserving the prior payloads in order.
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

/-- A successful addition to a stack of fewer than 1,000 elements
returns to the iteration checkpoint before the position update. -/
theorem Point.check
    (state : Point p live r m low sp fs err ret stop array count items buf cap
      (base + 684) cursor n bytes s)
    (env : Inputs p live m r base sp low fs err canary data k)
    (prog : Program p m base sp fs err canary ret r data stop program)
    (ready : SpareReady base sp fs (r 6) d s) (small : d < 1000) :
    ∃ u, CheckedTrace p s u ∧ Point p live r m low sp fs err ret stop
      array count items buf cap (base + 723) cursor n bytes u ∧
      u.mem = s.mem := by
  have image := state.frame.mapped prog.ready.text prog.ready.exec env.reserved.image
  obtain ⟨u, trace, dest, tls, top, bp, obj, same⟩ :=
    ready.check small.le image prog.ready.exec
  rw [ite_eq_right small.ne] at dest
  refine ⟨u, trace, ⟨dest, tls, ⟨top, bp, obj⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, same⟩
  all_goals rw [same]
  · exact state.frame
  · exact state.storage
  · exact state.head
  · exact state.reader
  · exact state.iter
  · exact state.position
  exact state.active

/-- The interpreter reads a complete push, appends the payload and reaches
the next checkpoint with the exact next cursor and token suffix. -/
theorem Current.step
    (state : Current p live r m (bias + coreAMD64EvalScriptBase) low sp fs err ret stop h)
    (prog : Program p m (bias + coreAMD64EvalScriptBase) sp fs err canary ret r data stop program)
    (env : Inputs p live m r (bias + coreAMD64EvalScriptBase) sp low fs err canary
      data program.length)
    (object : Numeric.Outside live low (r 7) (r 6) 32)
    (runtime : Runtime p live response bias fn sp low fs err canary ret data stop r f m
      program tokens)
    (run : History p live response bias fn sp low fs data stop program
      ⟨bias + coreAMD64EvalScriptBase, r, f, m, fs⟩ h)
    (pending : h.rest = op :: tail)
    (remaining : Suffix data program h.cursor (op :: tail))
    (parse : Script.Token.read op tail = some (token, rest))
    (pos : 0 < token.data.length) (bound : token.data.length ≤ 520)
    (limit : h.items.length < 1000) :
    let base := bias + coreAMD64EvalScriptBase
    ∃ g ptr, History p live response bias fn sp low fs data stop program ⟨base, r, f, m, fs⟩ g ∧
      Current p live r m base low sp fs err ret stop g ∧ Suffix data program g.cursor g.rest ∧
      g.rest = rest ∧ g.items = h.items ++ [(ptr, token.data)] := by
  obtain ⟨buf, s, loaded, read⟩ :=
    state.load prog env object runtime run remaining pending parse
  have next : Inputs p live s.mem r (bias + coreAMD64EvalScriptBase) sp low fs err canary
      data program.length := by
    simpa [word] using read.1.frame.inputs prog env
      (show 0 + program.length ≤ program.length by omega)
  have calls := runtime.insert _ _ _ _ _ _ _ run pending parse loaded read next
  obtain ⟨array, count, ptr, t, via, ready, point, _⟩ :=
    place read.1 prog next parse read.2.1 read.2.2 limit.le ⟨pos, bound, le_max_right ..⟩ calls
  obtain ⟨u, check, done, _⟩ := point.check env prog ready limit
  let g : Mark := ⟨u, array, count, h.items ++ [(ptr, token.data)], buf,
    max h.cap token.data.length, token.data, h.cursor + word token.byteSize, rest⟩
  obtain ⟨first, beginAt, history⟩ := run
  refine ⟨g, ptr, ⟨first, beginAt, history.tail ?_⟩, ⟨?_, le_max_right ..⟩,
    remaining.drop parse, rfl, rfl⟩
  · exact ⟨op, tail, token, rest, buf, s, array, count, ptr, u, pending, parse, loaded,
      ⟨t, via, check, done.site⟩, rfl⟩
  simpa only [g, List.length_append, List.length_cons, List.length_nil,
    Nat.add_sub_cancel] using done

end Sequence

end BtcLean.Impl.ISA.X86.Eval.Payload
