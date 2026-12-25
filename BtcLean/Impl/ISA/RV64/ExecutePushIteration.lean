import BtcLean.Impl.ISA.RV64.ExecutePushControl

/-!
  # Repeating a checked RV64 data push

  The call to Next may change the tokenizer and three Step slots.
  The opcode path then writes its spills, a new slice header and
  the main stack depth. Combining their frame facts recovers the
  state needed by the next iteration.

  Checked claims:
  * A checked push after any number of earlier items leaves the
    exact appended item and all earlier slots in the Step state.
  * The remaining script is the suffix at the new cursor and
    still parses completely.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word}
  {old sp vm pair script cap main alt ra g data : Word} {s t : State}
  {live protect : Word → Prop} {respond : State → Option State}
  {bytes rest : List UInt8} {i n d pos ordinal count : Nat} {token next : Script.Token}
  {capacity len sigCap index : Word} {step u w : State}

/-- An initialized stack allocation can receive another item at
any depth strictly below its capacity. -/
theorem PushStack.atDepth (h : PushStack p sp vm main d n) (space : i < n) :
    PushStack p sp vm main i n :=
  ⟨h.read, h.write, h.align, h.engine, h.update, h.aligned, space, h.items,
    h.first, h.clear, h.separate, h.away, h.barrier, h.flag, h.engineFlag, h.stackFlag⟩

/-- A complete read and its linked dispatcher path reach Step with
the new cursor, original counters, appended slot and earlier items
intact. The intermediate stores remain visible for framing. -/
theorem PushPath.afterEffects
    (push : PushPath p step.mem (dispatchBase old) vm main g data bytes d 1003
      pos capacity.toNat ordinal count token t)
    (path : ReadPath p (base old) vm g data bytes pos capacity.toNat
      ordinal count token rest step t)
    (fields : PushFields step.mem vm index) (calls : SavedCalls t.mem (base old) vm ra)
    (kept : Preserved live old 296 m t.mem)
    (env : Setup p live old m) (image : ParserImage p live m old g)
    (ctx : ParseInput p live m old g data capacity bytes)
    (engine : Allocated p live old vm 440)
    (items : Allocated p (roots live vm pair) old main (24 * 1003))
    (clear : Clear old vm 440) (free : StackClear live old)
    (frame : DispatchStack p live old vm main)
    (h : PushStack p (dispatchBase old) vm main d 1003)
    (array : DisjointRead (dispatchBase old) 472 main (24 * 1003))
    (inside : pos < bytes.length)
    (parsed : Script.Token.read bytes[pos] (bytes.drop (pos + 1)) = some (token, rest))
    (whole : Spend.Parses (bytes.drop pos)) :
    rest = bytes.drop (pos + token.byteSize) ∧ Spend.Parses rest ∧
    CheckedArrives p step (fun w =>
      PushAfter live m old vm main ra g data index bytes (pos + token.byteSize)
        capacity.toNat (d + 1) ordinal count w ∧
      PushItem p live m old main data d pos capacity.toNat token w.mem ∧
      PriorSlots main d step.mem w.mem ∧ PushControl vm step.mem w.mem ∧
      ∃ out, ReadEffects step.mem out (base old) vm ∧
        AfterPush out (dispatchBase old) vm main g data d 1003 pos capacity.toNat token w) := by
  obtain ⟨_, _, actual, tail⟩ := whole.read inside
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (actual.symm.trans parsed))
  have start := path.trace
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, read⟩ := path
  have effects := read.2.2.2.2.2.2.2.2.2.2
  obtain ⟨_, entry, _, _, _, dispatch, _, returned, _, _, _, _, _,
    _, w, opcode, _, last, done, post, _, access⟩ := push
  rw [pushTop] at post
  have ready := done.after post read calls (effects.pushFields fields clear)
    kept free env image ctx engine (separate clear).1 items frame h array
  exact ⟨(read.remaining tail).1, tail, w, start.trans (entry.trans
      ((dispatch.tail returned).trans (opcode.tail last))), ready,
    done.item ready ctx inside parsed access, effects.priorSlots done h array,
    done.control effects h clear, _, effects, done⟩

/-- A complete read and its linked dispatcher path reach Step with
the new cursor, original counters, appended slot and earlier items
intact, preserving the three control fields for the final check. -/
theorem PushPath.afterControl
    (push : PushPath p step.mem (dispatchBase old) vm main g data bytes d 1003
      pos capacity.toNat ordinal count token t)
    (path : ReadPath p (base old) vm g data bytes pos capacity.toNat
      ordinal count token rest step t)
    (fields : PushFields step.mem vm index) (calls : SavedCalls t.mem (base old) vm ra)
    (kept : Preserved live old 296 m t.mem)
    (env : Setup p live old m) (image : ParserImage p live m old g)
    (ctx : ParseInput p live m old g data capacity bytes)
    (engine : Allocated p live old vm 440)
    (items : Allocated p (roots live vm pair) old main (24 * 1003))
    (clear : Clear old vm 440) (free : StackClear live old)
    (frame : DispatchStack p live old vm main)
    (h : PushStack p (dispatchBase old) vm main d 1003)
    (array : DisjointRead (dispatchBase old) 472 main (24 * 1003))
    (inside : pos < bytes.length)
    (parsed : Script.Token.read bytes[pos] (bytes.drop (pos + 1)) = some (token, rest))
    (whole : Spend.Parses (bytes.drop pos)) :
    rest = bytes.drop (pos + token.byteSize) ∧ Spend.Parses rest ∧
    CheckedArrives p step (fun w =>
      PushAfter live m old vm main ra g data index bytes (pos + token.byteSize)
        capacity.toNat (d + 1) ordinal count w ∧
      PushItem p live m old main data d pos capacity.toNat token w.mem ∧
      PriorSlots main d step.mem w.mem ∧ PushControl vm step.mem w.mem) := by
  obtain ⟨suffix, whole, w, run, after, item, earlier, control, _⟩ :=
    push.afterEffects path fields calls kept env image ctx engine items clear free frame h
      array inside parsed whole
  exact ⟨suffix, whole, w, run, after, item, earlier, control⟩

/-- A complete read and its linked dispatcher path reach Step with
the new cursor, original counters, appended slot and earlier items
intact. The independent reader's remaining bytes still parse. -/
theorem PushPath.after
    (push : PushPath p step.mem (dispatchBase old) vm main g data bytes d 1003
      pos capacity.toNat ordinal count token t)
    (path : ReadPath p (base old) vm g data bytes pos capacity.toNat
      ordinal count token rest step t)
    (fields : PushFields step.mem vm index) (calls : SavedCalls t.mem (base old) vm ra)
    (kept : Preserved live old 296 m t.mem)
    (env : Setup p live old m) (image : ParserImage p live m old g)
    (ctx : ParseInput p live m old g data capacity bytes)
    (engine : Allocated p live old vm 440)
    (items : Allocated p (roots live vm pair) old main (24 * 1003))
    (clear : Clear old vm 440) (free : StackClear live old)
    (frame : DispatchStack p live old vm main)
    (h : PushStack p (dispatchBase old) vm main d 1003)
    (array : DisjointRead (dispatchBase old) 472 main (24 * 1003))
    (inside : pos < bytes.length)
    (parsed : Script.Token.read bytes[pos] (bytes.drop (pos + 1)) = some (token, rest))
    (whole : Spend.Parses (bytes.drop pos)) :
    rest = bytes.drop (pos + token.byteSize) ∧ Spend.Parses rest ∧
    CheckedArrives p step (fun w =>
      PushAfter live m old vm main ra g data index bytes (pos + token.byteSize)
        capacity.toNat (d + 1) ordinal count w ∧
      PushItem p live m old main data d pos capacity.toNat token w.mem ∧
      PriorSlots main d step.mem w.mem) := by
  obtain ⟨suffix, whole, w, path, next, item, prev, _⟩ :=
    push.afterControl path fields calls kept env image ctx engine items clear free frame h
      array inside parsed whole
  exact ⟨suffix, whole, w, path, next, item, prev⟩

/-- The first complete push returns to Step with one item and no
charged opcode, preserving the constructor control fields. -/
theorem FirstPush.afterControl
    (req : FirstPush p live m old vm main ra (r 27) data bytes capacity.toNat token rest s t)
    (success : Success p live old vm pair m r script len sigCap main alt s)
    (env : Setup p live old m) (image : ParserImage p live m old (r 27))
    (ctx : ParseInput p live m old (r 27) data capacity bytes)
    (clear : Clear old vm 440) (free : StackClear live old)
    (frame : DispatchStack p live old vm main)
    (array : DisjointRead (dispatchBase old) 472 main (24 * 1003))
    (nonempty : 0 < bytes.length)
    (parsed : Script.Token.read bytes[0] (bytes.drop 1) = some (token, rest)) :
    rest = bytes.drop token.byteSize ∧ Spend.Parses rest ∧
    CheckedArrives p (invoke s ra) (fun w =>
      PushAfter live m old vm main ra (r 27) data (if len = 0 then 1 else 0) bytes token.byteSize
        capacity.toNat 1 0 0 w ∧
      PushItem p live m old main data 0 0 capacity.toNat token w.mem ∧
      PushControl vm s.mem w.mem) := by
  obtain ⟨step, initial, entry, path, calls, _, kept, push⟩ := req
  have h := pushStackOfReturn (.of success) env ctx free clear frame array
  obtain ⟨suffix, whole, w, run, done, slot, _, control⟩ :=
    push.afterControl path (entry.pushFields success clear) calls kept env image ctx
      (returnedFrame success).engine (pair := pair) success.2.2.2.2.2.2.2.1 clear free
      frame h array nonempty parsed (by simpa using ctx.valid)
  rw [Nat.zero_add] at suffix done
  exact ⟨suffix, whole, w, initial.trans run, done, slot,
    (entry.control clear).trans control⟩

/-- The first complete push returns to Step with one item and no
charged opcode on the script selected by the actual engine. -/
theorem FirstPush.after
    (req : FirstPush p live m old vm main ra (r 27) data bytes capacity.toNat token rest s t)
    (success : Success p live old vm pair m r script len sigCap main alt s)
    (env : Setup p live old m) (image : ParserImage p live m old (r 27))
    (ctx : ParseInput p live m old (r 27) data capacity bytes)
    (clear : Clear old vm 440) (free : StackClear live old)
    (frame : DispatchStack p live old vm main)
    (array : DisjointRead (dispatchBase old) 472 main (24 * 1003))
    (nonempty : 0 < bytes.length)
    (parsed : Script.Token.read bytes[0] (bytes.drop 1) = some (token, rest)) :
    rest = bytes.drop token.byteSize ∧ Spend.Parses rest ∧
    CheckedArrives p (invoke s ra) (fun w =>
      PushAfter live m old vm main ra (r 27) data (if len = 0 then 1 else 0) bytes token.byteSize
        capacity.toNat 1 0 0 w ∧
      PushItem p live m old main data 0 0 capacity.toNat token w.mem) := by
  obtain ⟨step, initial, entry, path, calls, _, kept, push⟩ := req
  have h := pushStackOfReturn (.of success) env ctx free clear frame array
  obtain ⟨suffix, whole, w, run, done, slot, _⟩ :=
    push.after path (entry.pushFields success clear) calls kept env image ctx
      (returnedFrame success).engine (pair := pair) success.2.2.2.2.2.2.2.1 clear free
      frame h array nonempty parsed (by simpa using ctx.valid)
  rw [Nat.zero_add] at suffix done
  exact ⟨suffix, whole, w, initial.trans run, done, slot⟩

end BtcLean.Impl.ISA.RV64.Execute
