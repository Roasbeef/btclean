import BtcLean.Impl.ISA.RV64.ExecuteNilSlot

/-!
  # An RV64 nil push above the existing stack

  The nil case shares its prologue and saved link with data pushes.
  Its own OP_0 branch publishes a nil header at the old depth.

  Checked claims:
  * With space and no barrier, the linked dispatcher returns nil after
    the three spills, one depth change and one nil slice update.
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

/-- The dispatcher's OP_0 path returns to its saved link, preserves
the thread and stack pointers and writes a nil slice at depth d. -/
theorem dispatchNil (mapped : Mapped btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode m)
    (ex : TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size)
    (h : PushStack p sp vm main d slots)
    (stack : r 2 = sp + 104) (guard : DataAccess p.readable (r 27 + 16) 8)
    (room : (readLE m (r 27 + 16) 8).toNat < (sp + 104).toNat)
    (access : DataAccess p.readable (r 11) 1)
    (byte : readLE m (r 11) 1 = 0) (nilData : r 12 = 0)
    (record : DisjointRead sp 136 (r 11) 1) (ptr : r 10 = vm)
    (disabled : readLE m btcdRV64Barrier 4 = 0)
    (header : SliceAt m (vm + 288) main (word d) (word slots)) (even : r 1 &&& ~~~1 = r 1) :
    Returns p ⟨btcdRV64DispatchOpcodeBase, r, m⟩ (fun t =>
      t.pc = r 1 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.regs 10 = 0 ∧ t.regs 11 = 0 ∧
      t.mem = StackPush.write (zeroFrame m sp (r 1) 0 vm) vm main d 0 0 0) := by
  have write : Span p.writable sp 136 := by simpa using h.write.field 0 136 (by decide)
  have clear : DisjointRead sp 136 vm 440 := by simpa using h.clear.storeField 0 136 (by decide)
  have flag : DisjointRead sp 136 btcdRV64Barrier 4 := by
    simpa using h.flag.storeField 0 136 (by decide)
  have safe := pushCodeApart write ex
  obtain ⟨⟨pc, a, out⟩, entry, start, top, g, addr, arg, pay, size, capacity, mem⟩ :=
    dispatchEntry mapped ex safe write h.align stack guard room
  dsimp only at start top g addr arg pay size capacity mem
  subst pc out
  have input := (dispatchStores_framed m sp (r 1) (r 12) _ _ record).trans byte
  obtain ⟨⟨pc, b, out⟩, test, matched, rsp, tg, receiver, mem⟩ :=
    selectZero (r := a) (entry.mapped mapped ex.2) ex safe write h.align
      (by rw [arg]; exact access) (by rw [arg]; exact input) top (addr.trans ptr)
  dsimp only at matched rsp tg receiver mem
  subst pc out
  have entryPath := entry.trans test
  obtain ⟨⟨pc, c, out⟩, skip, ready, sp', g', array, arg', count, mem⟩ :=
    nilRoom (CheckedTrace.mapped entryPath mapped ex.2) ex h.engine h.aligned receiver
      (pushHeader header clear (r 1) (r 12)) h.space h.bound
  dsimp only at ready sp' g' array arg' count mem
  subst pc out
  have checked := entryPath.trans skip
  have off := (zeroFrame_framed m sp (r 1) (r 12) vm _ _ flag).trans disabled
  obtain ⟨items, aligned, _, _, slotFlag⟩ := h.slot
  obtain ⟨⟨pc, rs, out⟩, push, done, sp'', g'', mem⟩ :=
    storeNil (CheckedTrace.mapped checked mapped ex.2) ex (pushCodeApart h.update ex)
      (pushCodeApart items ex) h.update h.aligned items aligned h.engineFlag slotFlag h.barrier
      off arg' array count
  dsimp only at done sp'' g'' mem
  rw [nilData] at mem
  subst pc out
  have path := checked.trans push
  have link := pushLink h m (r 1) 0 0 0
  have read : DataAccess p.readable sp 8 := ⟨h.align, by simpa using h.read.field 0 8 (by decide)⟩
  obtain ⟨before, t, run, ret, last, dest, restored, same, heap, nil, zero⟩ :=
    leaveZero (CheckedTrace.mapped path mapped ex.2) ex (sp''.trans (sp'.trans rsp)) link even read
  exact ⟨before, t, path.trans run, ret, last, dest, restored.trans stack.symm,
    same.trans (g''.trans (g'.trans (tg.trans g))), nil, zero, heap⟩

end BtcLean.Impl.ISA.RV64.Execute
