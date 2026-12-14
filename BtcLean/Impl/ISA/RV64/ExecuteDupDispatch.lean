import BtcLean.Impl.ISA.RV64.ExecuteDupCall

/-!
  # A checked OP_DUP dispatch on RV64

  The comparison tree reaches the stack helper with one as its
  argument. The helper's return goes through the dispatcher epilogue.

  Checked claims:
  * For a live top item with a spare slot and the write barrier off,
    dispatchOpcode returns nil and appends the same header.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word}
  {old sp vm pair script cap main alt ra g data : Word} {s t : State}
  {live protect : Word → Prop} {respond : State → Option State}
  {bytes rest : List UInt8} {i n d pos ordinal count : Nat} {token next : Script.Token}
  {capacity len sigCap index value : Word} {step u w : State}

/-- OP_DUP returns to executeOpcode with one additional copy of
the top header. Both returns load actual saved links. -/
theorem dispatchDup (bound : d + 1 ≤ 1000)
    (mapped : Mapped btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode m)
    (ex : TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size)
    (image : Mapped btcdRV64DupNBase btcdRV64DupN m)
    (text : TextAccess p btcdRV64DupNBase btcdRV64DupN.size)
    (h : PushStack p sp vm main (d + 1) n) (deep : DupFrame p sp vm main n)
    (stack : r 2 = sp + 104) (guard : DataAccess p.readable (r 27 + 16) 8)
    (outside : DisjointRead sp 136 (r 27 + 16) 8)
    (room : (readLE m (r 27 + 16) 8).toNat < (sp + 104).toNat)
    (extra : (readLE m (r 27 + 16) 8).toNat < (dupBase sp + 128).toNat)
    (access : DataAccess p.readable (r 11) 1) (byte : readLE m (r 11) 1 = 118)
    (record : DisjointRead sp 136 (r 11) 1) (ptr : r 10 = vm)
    (disabled : readLE m btcdRV64Barrier 4 = 0)
    (header : SliceAt m (vm + 288) main (word (d + 1)) (word n))
    (elem : SliceAt m (StackPush.slot main d) value len cap) (even : r 1 &&& ~~~1 = r 1) :
    Returns p ⟨btcdRV64DispatchOpcodeBase, r, m⟩ (fun t =>
      t.pc = r 1 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.regs 10 = 0 ∧ t.regs 11 = 0 ∧
      t.mem = StackPush.write (beforeDup m sp (r 1) (r 12) vm) vm main (d + 1) value len cap) := by
  have write : Span p.writable sp 136 := by simpa using h.write.field 0 136 (by decide)
  have clear : DisjointRead sp 136 vm 440 := by simpa using h.clear.storeField 0 136 (by decide)
  have flag : DisjointRead sp 136 btcdRV64Barrier 4 := by
    simpa using h.flag.storeField 0 136 (by decide)
  have array : DisjointRead sp 136 main (24 * n) := by
    simpa using h.separate.storeField 0 136 (by decide)
  obtain ⟨⟨pc, a, out⟩, entry, start, top, g, addr, arg, _, _, _, mem⟩ :=
    dispatchEntry mapped ex (pushCodeApart write ex) write h.align stack guard room
  dsimp only at start top g addr arg mem
  subst pc out
  have kept := dispatchStores_framed m sp (r 1) (r 12)
  have touch : DataAccess p.readable vm 1 := by
    simpa using Spend.rvSlot h.engine h.aligned (off := 0) (n := 1)
      (by decide) (by decide) (by decide)
  obtain ⟨⟨pc, b, out⟩, select, chosen, link, rsp, tg, receiver, one, same⟩ :=
    selectDup (r := a) (entry.mapped mapped ex.2) ex (by rw [arg]; exact access)
      (by rw [arg]; exact (kept _ _ record).trans byte) touch (addr.trans ptr)
  dsimp only at chosen link rsp tg receiver one same
  subst pc out
  have thread := tg.trans g
  have path := entry.trans select
  have space := h.space
  have fits : 24 * d + 24 ≤ 24 * n := by omega
  obtain ⟨_, ⟨pc, c, out⟩, body, _, ret, dest, restored, thread', nil, zero, mem⟩ :=
    dupOne (r := b) bound (CheckedTrace.mapped path image text.2) text
      (by rw [dupTop]; exact h) deep.link deep.write deep.clear deep.away deep.flag deep.items
      (by rw [dupTop]; exact rsp.trans top) (by rw [thread]; exact guard)
      (by rw [thread, kept _ _ outside]; exact extra) receiver one (by rw [link]; decide)
      ((kept _ _ flag).trans disabled)
      (dupSlice kept (clear.field 288 24 (by decide)) header)
      (dupSlice kept (array.field _ _ fits) elem)
  dsimp only at dest restored thread' nil zero mem
  rw [link] at dest mem
  subst pc out
  have full := path.trans (body.tail ret)
  have read : DataAccess p.readable sp 8 := ⟨h.align, by simpa using h.read.field 0 8 (by decide)⟩
  obtain ⟨before, t, run, step, last, dest, stack', same, heap, left, right⟩ :=
    leaveDupDispatch (CheckedTrace.mapped full mapped ex.2) ex
      (restored.trans (rsp.trans top)) (dupLink h m (r 1) (r 12) value len cap) even read
  exact ⟨before, t, full.trans run, step, last, dest, stack'.trans stack.symm,
    same.trans (thread'.trans thread), left.trans nil, right.trans zero, heap⟩

end BtcLean.Impl.ISA.RV64.Execute
