import BtcLean.Impl.ISA.RV64.ExecuteDupStore

/-!
  # The linked RV64 DupN(1) return

  The existing data stack has room for one more header. Its last
  occupied item supplies all three words. The backing payload remains
  in place, so both headers refer to precisely the same bytes.

  Checked claims:
  * A disjoint frame preserves each input slice.
  * DupN(1) appends the top slice and returns nil through its saved link.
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

/-- Changes confined to a disjoint frame preserve all three slice words. -/
theorem dupSlice {k : Nat} {a : Word}
    (frame : Framed m heap sp k) (clear : DisjointRead sp k a 24)
    (header : SliceAt m a value len cap) : SliceAt heap a value len cap := by
  exact ⟨(frame _ _ (clear.field 0 8 (by decide))).trans header.1,
    (frame _ _ (clear.field 8 8 (by decide))).trans header.2.1,
    (frame _ _ (clear.field 16 8 (by decide))).trans header.2.2⟩

/-- At every positive legal starting depth, one requested duplicate
fits a spare slot. With the barrier off, DupN returns nil and its only
writes are its spills and the stack update using the original top. -/
theorem dupOne (bound : d + 1 ≤ 1000)
    (mapped : Mapped btcdRV64DupNBase btcdRV64DupN m)
    (ex : TextAccess p btcdRV64DupNBase btcdRV64DupN.size)
    (h : PushStack p (sp + 136) vm main (d + 1) n)
    (link : DataAccess p.readable sp 8) (write : Span p.writable sp 156)
    (clear : DisjointRead sp 156 vm 440) (away : DisjointRead sp 156 main (24 * n))
    (flag : DisjointRead sp 156 btcdRV64Barrier 4)
    (items : Span p.readable main (24 * n))
    (stack : r 2 = sp + 136) (guard : DataAccess p.readable (r 27 + 16) 8)
    (room : (readLE m (r 27 + 16) 8).toNat < (sp + 128).toNat)
    (ptr : r 10 = vm + 288) (one : r 11 = 1) (even : r 1 &&& ~~~1 = r 1)
    (disabled : readLE m btcdRV64Barrier 4 = 0)
    (header : SliceAt m (vm + 288) main (word (d + 1)) (word n))
    (elem : SliceAt m (StackPush.slot main d) value len cap) :
    Returns p ⟨btcdRV64DupNBase, r, m⟩ (fun t =>
      t.pc = r 1 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.regs 10 = 0 ∧ t.regs 11 = 0 ∧
      t.mem = StackPush.write (dupSpills m sp (r 1) (vm + 288)) vm main (d + 1) value len cap) := by
  obtain ⟨⟨pc, a, out⟩, entry, start, top, g, receiver, left, copies, mem⟩ :=
    dupEntry mapped ex (pushCodeApart write ex) write link.1 stack guard room one
  dsimp only at start top g receiver left copies mem
  rw [ptr] at receiver mem
  subst pc out
  have kept := dupSpills_framed m sp (r 1) (vm + 288)
  have liveHeader := dupSlice kept (clear.field 288 24 (by decide)) header
  have space := h.space
  have fits : 24 * d + 24 ≤ 24 * n := by omega
  have prv := (h.atDepth (show d < n by omega)).slot
  have before := dupSlice kept (away.field _ _ fits) elem
  have read := h.engine.field 288 24 (by decide)
  have align : (vm + 288 : Word).toNat % 8 = 0 := by
    have := h.aligned
    simp only [BitVec.toNat_add, BitVec.ofNat_eq_ofNat, BitVec.reduceToNat]
    omega
  have image := entry.mapped mapped ex.2
  obtain ⟨⟨pc, b, out⟩, peek, loaded, rsp, tg, address, repeatCount, ok, stride,
    buf, size, cap', same⟩ :=
    dupRead bound image ex read align (items.field _ _ fits) prv.2.1
      receiver left copies liveHeader before
  dsimp only at loaded rsp tg address repeatCount ok stride buf size cap' same
  subst pc out
  obtain ⟨⟨pc, c, out⟩, roomPath, ready, sp', g', arg, arg', next, array, width,
    payload, length, capacity, same⟩ :=
    dupRoom image ex read align address ok liveHeader h.space h.bound
  dsimp only at ready sp' g' arg arg' next array width payload length capacity same
  subst pc out
  obtain ⟨slot, aligned, _, _, slotFlag⟩ := h.slot
  obtain ⟨⟨pc, rs, out⟩, store, done, sp'', g'', lastCount, mem⟩ :=
    dupStore image ex (pushCodeApart h.update ex) (pushCodeApart slot ex)
      h.update h.aligned slot aligned h.engineFlag slotFlag h.barrier
      ((kept _ _ flag).trans disabled) arg array next (width.trans stride)
  dsimp only at done sp'' g'' lastCount mem
  rw [payload, buf, length, size, capacity, cap'] at mem
  subst pc out
  have path := entry.trans (peek.trans (roomPath.trans store))
  have saved := StackPush.read ((clear.flip.storeField 296 8 (by decide)).field 0 8
    (by decide)) ((away.field (24 * (d + 1)) 24 (by omega)).flip.field 0 8 (by decide))
    (dupSpills m sp (r 1) (vm + 288)) value len cap
  rw [BitVec.add_zero] at saved
  obtain ⟨before, t, run, ret, last, dest, restored, same, heap, nil, zero⟩ :=
    leaveDup (CheckedTrace.mapped path mapped ex.2) ex (lastCount.trans (arg'.trans repeatCount))
      (sp''.trans (sp'.trans (rsp.trans top))) (saved.trans (dupSpills_links ..).1) even link
  exact ⟨before, t, path.trans run, ret, last, dest, restored.trans stack.symm,
    same.trans (g''.trans (g'.trans (tg.trans g))), nil, zero, heap⟩

end BtcLean.Impl.ISA.RV64.Execute
