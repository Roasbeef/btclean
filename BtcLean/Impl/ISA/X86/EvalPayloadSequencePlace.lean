import BtcLean.Impl.ISA.X86.EvalPayloadSequenceUpdated

/-!
  # Placing one payload before the x86-64 stack-size test

  Both allocation paths rejoin the same check at +684. A caller may
  inspect the exact state there even on the first excessive push.

  Checked claims:
  * Growth and in-place publication append the exact token payload.
  * The interpreter still has the old opcode position and the advanced
    byte cursor when it tests the new stack depth.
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

variable {program : List UInt8} {h : Mark} {dest : Word} {position : Nat}

/-- The linked insertion reaches the combined depth test with one
additional vector, all earlier bytes, and the reader preserved. The
stack may hold more items than the script has pushed so far. -/
theorem place
    (state : Point p live r m low sp fs err ret stop array count items buf cap
      (bias + coreAMD64EvalScriptBase + 533) cursor position token.data s)
    (prog : Program p m (bias + coreAMD64EvalScriptBase) sp fs err canary ret r data stop program)
    (env : Inputs p live s.mem r (bias + coreAMD64EvalScriptBase) sp low fs err canary data k)
    (parse : Script.Token.read op tail = some (token, rest))
    (yes : s.regs 0 = 1) (opcode : readLE s.mem (sp + 180#64) 4 = word token.opcode.toNat)
    (small : items.length ≤ 1000)
    (size : 0 < token.data.length ∧ token.data.length ≤ 520 ∧ token.data.length ≤ cap)
    (runtime : AddRuntime p (inserting live buf cap items) response bias fn sp low fs (r 7)
      array buf items.length count token.data.length s) :
    let base := bias + coreAMD64EvalScriptBase
    ∃ fresh next ptr t,
      Placed p (inserting live buf cap items) response bias fn sp low fs (r 7)
        array fresh buf ptr items.length count next token.data.length s t ∧
      SpareReady base sp fs (r 6) items.length t ∧
      Point p live r m low sp fs err ret stop fresh next (items ++ [(ptr, token.data)]) buf cap
        (base + 684) cursor position token.data t ∧
      Updated live low sp (r 7) s.mem t.mem := by
  obtain ⟨pc, rs, flags, heap, seg⟩ := s
  have loc := state.site
  have thread := state.tls
  dsimp only at loc thread env yes opcode
  subst pc seg
  have top := state.regs.1
  have bp := state.regs.2.1
  have obj := state.regs.2.2
  have space := state.storage.stored.2.1.withReader state.storage.stored.2.2 state.storage.reader
  have object := env.copy.output.1
  rcases state.storage.fits.eq_or_lt with full | room
  · subst count
    rw [AddRuntime, ite_eq_left rfl] at runtime
    have layout := state.full prog env small size
    obtain ⟨fresh, ptr, t, calls, slots, data, _, ready, result⟩ :=
      fullPush layout top bp yes state.frame.version state.active opcode parse runtime
    rw [obj] at ready
    have added := result.appendItems state.storage.stored.1 space.1
      (env.copy.frame.mono (fun _ h => .inl h)) (object.mono (fun _ h => .inl h)) size.1 slots data
    have keep : Updated live low sp (r 7) heap t.mem :=
      fun _ _ span gap _ away =>
        result.effects _ _ (span.mono fun _ h => .inl (.inl h)) gap away
    have pos := state.storage.depth
    have active := (congrArg (BitVec.truncate 32) (result.frame 112 4 (by decide))).trans
      state.active
    refine ⟨fresh, _, ptr, t, ?_, ready, state.updated prog env ready.1 ready.2.1
      ⟨ready.2.2.1, ready.2.2.2.1, ready.2.2.2.2.2.2.2⟩ keep active result.reader
        result.head (by omega) added, keep⟩
    rw [Placed, ite_eq_left rfl]
    exact ⟨rfl, calls⟩
  rw [AddRuntime, ite_eq_right room.ne] at runtime
  have layout := spareInputs (state.spare prog env small room size) env.copy.depth
    env.copy.write env.copy.output.2.2.2 (space.2.2.apart env.copy.frame).flip
  obtain ⟨ptr, t, calls, payload, ready, result⟩ :=
    sparePush layout top bp yes state.frame.version state.active opcode parse runtime.1
  rw [obj] at ready
  have link : Span live (sp - 8) 8 := by
    rw [linkAt env.copy.depth]
    exact env.copy.frame.field 112 8 (by decide)
  have keep : Updated live low sp (r 7) heap t.mem := by
    intro a j span child spill away
    have protectedSpan : Span (inserting live buf cap items) a j :=
      span.mono fun _ h => .inl (.inl h)
    have clipped := keepSpan (sp := sp) protectedSpan
      (by rw [scratchAt env.copy.depth]; exact child.storeField 96 16 (by decide))
    exact result.effects _ _ (clipped.mono fun _ h => .inl h)
      (by rw [linkAt env.copy.depth]; exact child.storeField 112 8 (by decide))
      spill (away.storeField 8 8 (by decide))
      ((space.2.1.apart protectedSpan).storeField (24 * items.length) 24 (by omega))
  have added : Appended p (withBuffer live buf cap) t.mem array count
      (items ++ [(ptr, token.data)]) := by
    have fresh := runtime.fresh calls payload
    refine ⟨?_, space.1.appendWithArray size.1 space.2.1 fresh⟩
    have same := keepItems (sp := sp) (live := withBuffer live buf cap) space.1 (by
      rw [scratchAt env.copy.depth]
      exact (env.copy.frame.field 96 16 (by decide)).mono fun _ h => .inl h)
    unfold inserting at result payload
    rw [same] at result payload
    have owned := space.1.restrict (more := spareKept (withBuffer live buf cap) sp)
      fun _ h => h.1
    have slots := StackItems.restrictFresh space.2.1
      (more := withItems (spareKept (withBuffer live buf cap) sp) items)
      fun _ h => h.imp_left fun kept => kept.1
    exact (result.appendItems state.storage.stored.1 owned
      (keepCaller (link.mono (fun _ h => .inl h)) layout.link.2.2.1)
      (keepCaller ((env.reserved.frame.field 112 8 (by decide)).mono (fun _ h => .inl h))
        (layout.frame.2.2.field 112 8 (by decide)))
      (keepCaller (object.mono (fun _ h => .inl h)) layout.object.2.2.1)
      size.1 room slots payload).1
  refine ⟨array, count, ptr, t, ?_, ready, state.updated prog env ready.1 ready.2.1
    ⟨ready.2.2.1, ready.2.2.2.1, ready.2.2.2.2.2.2.2⟩ keep result.active result.reader
      result.head room added, keep⟩
  rw [Placed, ite_eq_right room.ne]
  exact ⟨rfl, rfl, calls⟩

end Sequence

end BtcLean.Impl.ISA.X86.Eval.Payload
