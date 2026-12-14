import BtcLean.Impl.ISA.RV64.ExecutePushStack

/-!
  # Returning a data push from RV64 dispatchOpcode

  OP_0 and the other push opcodes share the first three spill
  stores. From the common saved receiver the data branch reads
  the live header and appends the slice before restoring the link.

  Checked claims:
  * All three frame stores preserve the original stack header.
  * The checked dispatcher returns nil through its own saved link.
    The only non-frame stores are the exact shared stack update.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 32768

variable {p : Permissions} {sp bp vm g data : Word} {r : Nat → Word} {m heap : Memory}
  {bytes rest : List UInt8} {pos cap ordinal count : Nat} {token : Script.Token} {s t : State}

open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)

variable {main ra : Word} {d slots : Nat}

/-- The three common dispatcher stores miss the original stack header. -/
theorem pushHeader (header : SliceAt m (vm + 288) main (word d) (word slots))
    (clear : DisjointRead sp 136 vm 440) (ra data : Word) :
    SliceAt (zeroFrame m sp ra data vm) (vm + 288) main (word d) (word slots) := by
  have keep := zeroFrame_framed m sp ra data vm
  simp only [SliceAt, BitVec.add_assoc, BitVec.reduceAdd, BitVec.ofNat_eq_ofNat,
    keep _ _ (clear.field 288 8 (by decide)), keep _ _ (clear.field 296 8 (by decide)),
    keep _ _ (clear.field 304 8 (by decide))]
  simpa only [SliceAt, BitVec.add_assoc, BitVec.reduceAdd, BitVec.ofNat_eq_ofNat] using header

/-- The dispatcher restores its link from the first spill slot. -/
theorem pushLink (h : PushStack p sp vm main d slots) (m : Memory) (ra ptr len cap : Word) :
    readLE (StackPush.write (zeroFrame m sp ra ptr vm) vm main d ptr len cap) sp 8 = ra := by
  have keep := StackPush.read ((h.clear.flip.storeField 296 8 (by decide)).field 0 8
    (by decide)) (h.slot.2.2.1.flip.field 0 8 (by decide)) (zeroFrame m sp ra ptr vm) ptr len cap
  rw [BitVec.add_zero] at keep
  rw [keep]
  suffices readLE (zeroFrame m sp ra ptr vm) (sp + 0) 8 = ra by simpa using this
  simp (disch := decide) only [zeroFrame, dispatchStores, DisjointRead.read_field]
  exact Scan.read_eight ..

/-- For a data push with spare stack capacity and the barrier off,
dispatchOpcode appends the supplied slice, restores both stack and
thread registers, and returns a nil error by a checked return. -/
theorem dispatchPush (mapped : Mapped btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode m)
    (ex : TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size)
    (h : PushStack p sp vm main d slots)
    (stack : r 2 = sp + 104) (guard : DataAccess p.readable (r 27 + 16) 8)
    (room : (readLE m (r 27 + 16) 8).toNat < (sp + 104).toNat)
    (access : DataAccess p.readable (r 11) 1)
    (lo : 0 < (readLE m (r 11) 1).toNat) (hi : (readLE m (r 11) 1).toNat ≤ 78)
    (record : DisjointRead sp 136 (r 11) 1) (ptr : r 10 = vm)
    (disabled : readLE m btcdRV64Barrier 4 = 0)
    (header : SliceAt m (vm + 288) main (word d) (word slots)) (even : r 1 &&& ~~~1 = r 1) :
    Returns p ⟨btcdRV64DispatchOpcodeBase, r, m⟩ (fun t =>
      t.pc = r 1 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.regs 10 = 0 ∧ t.regs 11 = 0 ∧
      t.mem = StackPush.write (zeroFrame m sp (r 1) (r 12) vm) vm main d (r 12) (r 13) (r 14)) := by
  have write : Span p.writable sp 136 := by simpa using h.write.field 0 136 (by decide)
  have clear : DisjointRead sp 136 vm 440 := by simpa using h.clear.storeField 0 136 (by decide)
  have flag : DisjointRead sp 136 btcdRV64Barrier 4 := by
    simpa using h.flag.storeField 0 136 (by decide)
  have safe := pushCodeApart write ex
  obtain ⟨⟨pc, a, out⟩, entry, start, top, g, addr, arg, pay, size, capacity, mem⟩ :=
    dispatchEntry mapped ex safe write h.align stack guard room
  dsimp only at start top g addr arg pay size capacity mem
  subst pc out
  have input := dispatchStores_framed m sp (r 1) (r 12) _ _ record
  obtain ⟨⟨pc, b, out⟩, test, matched, rsp, tg, receiver, pay', size', cap', mem⟩ :=
    selectPush (r := a) (entry.mapped mapped ex.2) ex safe write h.align
      (by rw [arg]; exact access) (by rw [arg]; exact input) lo hi top (addr.trans ptr)
  dsimp only at matched rsp tg receiver pay' size' cap' mem
  subst pc out
  have entryPath := entry.trans test
  obtain ⟨⟨pc, c, out⟩, skip, ready, sp', g', array, arg', count, pay'', size'', cap'', mem⟩ :=
    pushRoom (CheckedTrace.mapped entryPath mapped ex.2) ex h.engine h.aligned receiver
      (pushHeader header clear (r 1) (r 12)) h.space h.bound
  dsimp only at ready sp' g' array arg' count pay'' size'' cap'' mem
  subst pc out
  have checked := entryPath.trans skip
  have off := (zeroFrame_framed m sp (r 1) (r 12) vm _ _ flag).trans disabled
  obtain ⟨items, aligned, _, _, slotFlag⟩ := h.slot
  obtain ⟨⟨pc, rs, out⟩, push, done, sp'', g'', mem⟩ :=
    storePush (CheckedTrace.mapped checked mapped ex.2) ex (pushCodeApart h.update ex)
      (pushCodeApart items ex) h.update h.aligned items aligned h.engineFlag slotFlag h.barrier
      off arg' array count
  dsimp only at done sp'' g'' mem
  rw [pay'', pay', pay, size'', size', size, cap'', cap', capacity] at mem
  subst pc out
  have path := checked.trans push
  have link := pushLink h m (r 1) (r 12) (r 13) (r 14)
  have read : DataAccess p.readable sp 8 := ⟨h.align, by simpa using h.read.field 0 8 (by decide)⟩
  obtain ⟨before, t, run, ret, last, dest, restored, same, heap, nil, zero⟩ :=
    leavePush (CheckedTrace.mapped path mapped ex.2) ex (sp''.trans (sp'.trans rsp)) link even read
  exact ⟨before, t, path.trans run, ret, last, dest, restored.trans stack.symm,
    same.trans (g''.trans (g'.trans (tg.trans g))), nil, zero, heap⟩

end BtcLean.Impl.ISA.RV64.Execute
