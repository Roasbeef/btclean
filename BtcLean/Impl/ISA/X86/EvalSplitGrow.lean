import BtcLean.Impl.ISA.X86.EvalSplitPoint

/-!
  # Growing the inherited x86-64 stack on a new script

  The stack limit depends on the number of live stack items. The
  interpreter's opcode position instead counts iterations of the
  current script. Keep these numbers separate across the linked
  growth helper and the following depth check.

  Checked claims:
  * A full nonempty stack below the limit doubles its capacity.
  * All earlier items and the new top are in their original order.
  * The depth check reaches +723 before the opcode position changes.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Payload.Split

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Tokenizer (word)
open StackCopy (DataAllocation)
open StackItems (Items Owned withItems)
open Sequence (Point Frame Stack occupied protect inserting)

set_option maxRecDepth 65536

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {f : Flags}
  {base bias sp low fs err ret canary fn old ptr buf data stop fresh cursor : Word}
  {live : Word → Prop} {response : State → Option State} {s t u : State}
  {op : UInt8} {tail bytes rest program : List UInt8} {token : Script.Token}
  {items : Items} {cap count k n : Nat}

/-- With room in the consensus depth bound, growing a full array
adds the new item after the prior stack and reaches the position
update without changing the current script's counter. -/
theorem grow
    (state : Point p live r m low sp fs err ret stop old items.length items buf cap
      (bias + coreAMD64EvalScriptBase + 533) cursor n token.data s)
    (prog : Program p m (bias + coreAMD64EvalScriptBase) sp fs err canary ret r data stop program)
    (env : Inputs p live s.mem r (bias + coreAMD64EvalScriptBase) sp low fs err canary data k)
    (parse : Script.Token.read op tail = some (token, rest))
    (yes : s.regs 0 = 1) (opcode : readLE s.mem (sp + 180#64) 4 = word token.opcode.toNat)
    (small : items.length < 1000)
    (size : 0 < token.data.length ∧ token.data.length ≤ 520 ∧ token.data.length ≤ cap)
    (runtime : FullRuntime p (inserting live buf cap items) response bias fn sp low fs
      (r 7) old buf items.length token.data.length s) :
    let base := bias + coreAMD64EvalScriptBase
    ∃ fresh ptr t u,
      FullVia p (inserting live buf cap items) response bias fn sp low fs (r 7)
        old fresh buf ptr items.length token.data.length s t ∧
      CheckedTrace p t u ∧
      Point p live r m low sp fs err ret stop fresh (2 * items.length)
        (items ++ [(ptr, token.data)]) buf cap (base + 723) cursor n token.data u := by
  obtain ⟨pc, rs, flags, mem, seg⟩ := s
  have loc := state.site
  have thread := state.tls
  dsimp only at loc thread env yes opcode
  subst pc seg
  obtain ⟨top, bp, obj⟩ := state.regs
  have space := state.storage.stored.2.1.withReader state.storage.stored.2.2 state.storage.reader
  have layout := state.full prog env small.le size
  obtain ⟨array, address, t, calls, slots, copied, _, ready, result⟩ :=
    fullPush layout top bp yes state.frame.version state.active opcode parse runtime
  rw [obj] at ready
  have added := result.appendItems state.storage.stored.1 space.1
    (env.copy.frame.mono (fun _ h => .inl h)) (env.copy.output.1.mono (fun _ h => .inl h))
    size.1 slots copied
  have keep : Sequence.Updated live low sp (r 7) mem t.mem :=
    fun _ _ span gap _ away =>
      result.effects _ _ (span.mono fun _ h => .inl (.inl h)) gap away
  have pos := state.storage.depth
  have active := (congrArg (BitVec.truncate 32) (result.frame 112 4 (by decide))).trans state.active
  have pushed := state.updated prog env ready.1 ready.2.1
    ⟨ready.2.2.1, ready.2.2.2.1, ready.2.2.2.2.2.2.2⟩ keep active result.reader
    result.head (by omega) added
  have image := pushed.frame.mapped prog.ready.text prog.ready.exec env.reserved.image
  obtain ⟨u, trace, dest, tls, cur, fp, script, same⟩ :=
    ready.check small.le image prog.ready.exec
  rw [ite_eq_right small.ne] at dest
  refine ⟨array, address, t, u, calls, trace, dest, tls, ⟨cur, fp, script⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals rw [same]
  · exact pushed.frame
  · exact pushed.storage
  · exact pushed.head
  · exact pushed.reader
  · exact pushed.iter
  · exact pushed.position
  exact pushed.active

end BtcLean.Impl.ISA.X86.Eval.Payload.Split
