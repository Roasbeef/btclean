import BtcLean.Impl.ISA.RV64.ExecutePositiveSpend
import BtcLean.Impl.ISA.RV64.ExecuteSingletonLoop

/-!
  # RV64 positive push with a remaining script

  The initial tokenizer call sees the full script and the actual
  length. Only the opcode-local dispatch and allocation proofs need
  the width and record of the first byte.

  Checked claims:
  * The first byte inherits its parser and table permissions.
  * Beginning with OP_1 through OP_16 reaches Step with the encoded
    number on the main stack after the reached byte allocation.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer (Storage Keeps word)
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {live protect during : Word → Prop} {m heap : Memory} {r : Nat → Word}
  {old sp vm pair script cap main alt ra g : Word} {s t start : State}
  {respond : State → Option State} {buf : Word} {n : Nat} {op : UInt8} {out : Memory}
  {count : Nat} {tail : List UInt8}

/-- A nonempty width-one script provides the same protected tables,
guard and byte permissions for its first opcode alone. -/
theorem firstByte (ctx : Parsing p live m old g script (op :: tail)) :
    Parsing p live m old g script [op] := by
  have access := ctx.access
  have firstSpan {permit : Word → Prop} (h : Span permit script (op :: tail).length) :
      Span permit script [op].length := by
    simpa using h.field 0 1 (by simp)
  have firstGap {a : Word} {k : Nat} (h : DisjointRead a k script (op :: tail).length) :
      DisjointRead a k script [op].length := by
    simpa using h.field 0 1 (by simp)
  refine ⟨⟨access.layout, access.guard, access.guardFrame, access.guardSpill,
      ⟨firstGap access.tables.1, access.tables.2⟩, ⟨firstGap access.spill.1, access.spill.2⟩,
      access.separate, access.barrier, access.flag, access.flagSpill, ?_⟩,
    ctx.parser, ctx.next, ctx.guard, ctx.apart, ctx.room, ⟨firstGap ctx.outside.1, ctx.outside.2⟩,
    firstSpan ctx.backing, ctx.pointer, ctx.records, ctx.hits, ?_, ctx.tables, ?_⟩
  all_goals
    intro i hi
    have eq : i = 0 := by simp at hi; omega
    subst i
  · obtain ⟨slot, byte, span, record⟩ := access.lookup 0 (by simp)
    exact ⟨slot, byte, firstSpan span, record⟩
  · exact ctx.contents 0 (by simp)
  exact ctx.width 0 (by simp)

/-- On a returned engine whose locking script begins with a positive
constant, Execute reaches Step with that value on the stack regardless
of the remaining width-one bytes. -/
theorem firstNumber (ret : Returned p live respond old vm pair main alt r m script 0 cap s)
    (env : Setup p live old m) (images : Images p live old m)
    (ctx : Parsing p live m old (r 27) (r 10) (op :: tail))
    (code : Loaded live old m btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode
      (TextAccess p btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size))
    (dispatch : Loaded live old m btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode
      (TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size))
    (push : Loaded live old m btcdRV64PushIntBase btcdRV64PushInt
      (TextAccess p btcdRV64PushIntBase btcdRV64PushInt.size))
    (support : StackSetup p live old m)
    (elem : Loaded live old m btcdRV64ByteTypeBase btcdRV64ByteType
      (Span p.readable btcdRV64ByteTypeBase btcdRV64ByteType.size))
    (table : Span p.readable btcdRV64OpcodesBase (256 * 32))
    (stack : r 2 = old + 200) (free : StackClear live old)
    (apart : ∀ vm pair t, ViaPair p live respond old vm pair r m t →
      Clear old vm 440 ∧ Clear old pair 48)
    (frame : NumberStack p live old vm main) (regions : NumberLive live protect old vm main)
    (room : (readLE m (r 27 + 16) 8).toNat < (dispatchBase old).toNat)
    (size : r 11 = word (op :: tail).length) (limit : (op :: tail).length ≤ 10000)
    (lo : 0 < n) (hi : n ≤ 16) (opcode : op.toNat = 80 + n)
    (ra : Word) (runtime : NumberRuntime p protect respond (numberBase old) (r 27) (invoke s ra)) :
    ∃ buf u, ViaNumber p protect respond (numberBase old) (r 27) buf (invoke s ra) u ∧
      AfterPositive p live protect m s.mem old vm main ra (r 27) buf op n u := by
  have small : op.toNat ≤ 96 := by omega
  obtain ⟨t, run, req⟩ := firstDispatch ret env images ctx code table stack free apart
    size (by simp) limit small ra
  have clear := (objectsClear ret apart).1
  obtain ⟨_, _, _, _, h⟩ := ret
  have head := firstByte ctx
  obtain ⟨u, select, pos⟩ := req.positive h head dispatch table free frame.caller lo hi opcode
  obtain ⟨v, reach, call, mem⟩ := pos.request h head push support elem free frame room lo hi
  obtain ⟨buf, w, path, result⟩ :=
    returnNumber (run.trans (select.trans reach)) call mem h env push free clear frame
      regions runtime lo hi
  obtain ⟨_, out, trace, _, last, saved⟩ :=
    result.resume h code dispatch free clear frame regions hi
  exact ⟨buf, out, path.append (trace.tail last), saved⟩

end BtcLean.Impl.ISA.RV64.Execute
