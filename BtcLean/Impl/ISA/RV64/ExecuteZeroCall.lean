import BtcLean.Impl.ISA.RV64.ExecuteZeroPush

/-!
  # A checked RV64 dispatcher call for OP_0

  The dispatcher uses the incoming opcode record. It saves the link,
  payload pointer and receiver before pushing a nil slice.

  Checked claims:
  * The dispatcher writes only its three saved words, the main
    stack depth and the first item.
  * A zero record and an empty stack lead to a decoded return with
    a nil error and a one-element stack.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word}
  {sp vm main ra data : Word}

/-- The three prologue stores on the OP_0 path. -/
def zeroFrame (m : Memory) (sp ra data vm : Word) : Memory :=
  storeLE 8 (dispatchStores m sp ra data) (sp + 112) vm

/-- All prologue stores belong to the dispatcher frame and the
argument spill area in the caller. -/
theorem zeroFrame_framed (m : Memory) (sp ra data vm : Word) :
    Framed m (zeroFrame m sp ra data vm) sp 136 :=
  Framed.write (by decide) (dispatchStores_framed _ _ _ _)

/-- The main stack header survives the three prologue stores. -/
theorem zeroFrame_empty (empty : SliceAt m (vm + 288) main 0 1003)
    (clear : DisjointRead sp 136 vm 440) (ra data : Word) :
    SliceAt (zeroFrame m sp ra data vm) (vm + 288) main 0 1003 := by
  have keep := zeroFrame_framed m sp ra data vm
  simp only [SliceAt, BitVec.add_assoc, BitVec.reduceAdd, BitVec.ofNat_eq_ofNat,
    keep _ _ (clear.field 288 8 (by decide)), keep _ _ (clear.field 296 8 (by decide)),
    keep _ _ (clear.field 304 8 (by decide))]
  simpa only [SliceAt, BitVec.add_assoc, BitVec.reduceAdd, BitVec.ofNat_eq_ofNat] using empty

/-- The dispatcher returns with only its spills and the push visible. -/
def zeroReturn (m : Memory) (sp ra data vm main : Word) : Memory :=
  pushedZero (zeroFrame m sp ra data vm) vm main

/-- The dispatcher link remains in its original slot through the push. -/
theorem zeroReturn_link (clear : DisjointRead sp 136 vm 440)
    (apart : DisjointRead sp 136 main 24) (m : Memory) (ra data : Word) :
    readLE (zeroReturn m sp ra data vm main) sp 8 = ra := by
  have keep := pushedZero_read ((clear.flip.storeField 296 8 (by decide)).field 0 8
    (by decide)) (apart.flip.field 0 8 (by decide)) (zeroFrame m sp ra data vm)
  suffices readLE (zeroReturn m sp ra data vm main) (sp + 0) 8 = ra by simpa using this
  erw [zeroReturn, keep]
  simp (disch := decide) only [zeroFrame, dispatchStores, DisjointRead.read_field]
  exact Scan.read_eight ..

/-- The stored item is the nil slice and the new stack length is one. -/
theorem zeroReturn_fields (empty : SliceAt m (vm + 288) main 0 1003)
    (clear : DisjointRead sp 136 vm 440) (away : DisjointRead main 24 vm 440)
    (ra data : Word) :
    SliceAt (zeroReturn m sp ra data vm main) (vm + 288) main 1 1003 ∧
      SliceAt (zeroReturn m sp ra data vm main) main 0 0 0 :=
  pushedZero_fields _ (zeroFrame_empty empty clear ra data) away

/-- The empty stack push from the linked dispatcher entry to
its checked return preserves the caller stack pointer and g. -/
theorem dispatchZero (mapped : Mapped btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode m)
    (ex : TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size)
    (safe : DisjointRead sp 136 btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size)
    (code : DisjointRead vm 440 btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size)
    (slot : DisjointRead main 24 btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size)
    (write : Span p.writable sp 136) (align : sp.toNat % 8 = 0)
    (read : DataAccess p.readable sp 8) (stack : r 2 = sp + 104)
    (guard : DataAccess p.readable (r 27 + 16) 8)
    (room : (readLE m (r 27 + 16) 8).toNat < (sp + 104).toNat)
    (access : DataAccess p.readable (r 11) 1) (byte : readLE m (r 11) 1 = 0)
    (record : DisjointRead sp 136 (r 11) 1) (ptr : r 10 = vm)
    (clear : DisjointRead sp 136 vm 440) (apart : DisjointRead sp 136 main 24)
    (engine : Span p.readable vm 440) (update : Span p.writable vm 440)
    (aligned : vm.toNat % 8 = 0) (items : Span p.writable main 24) (first : main.toNat % 8 = 0)
    (flag : DisjointRead sp 136 btcdRV64Barrier 4)
    (engineFlag : DisjointRead vm 440 btcdRV64Barrier 4)
    (slotFlag : DisjointRead main 24 btcdRV64Barrier 4)
    (barrier : DataAccess p.readable btcdRV64Barrier 4)
    (disabled : readLE m btcdRV64Barrier 4 = 0)
    (empty : SliceAt m (vm + 288) main 0 1003) (even : r 1 &&& ~~~1 = r 1) :
    Returns p ⟨btcdRV64DispatchOpcodeBase, r, m⟩ (fun t =>
      t.pc = r 1 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.regs 10 = 0 ∧ t.regs 11 = 0 ∧
      t.mem = zeroReturn m sp (r 1) (r 12) vm main) := by
  obtain ⟨⟨pc, a, out⟩, entry, start, top, g, addr, arg, _, _, _, mem⟩ :=
    dispatchEntry mapped ex safe write align stack guard room
  dsimp only at start top g addr arg mem
  subst pc out
  have input := (dispatchStores_framed m sp (r 1) (r 12) _ _ record).trans byte
  obtain ⟨⟨pc, b, out⟩, test, matched, rsp, tg, receiver, mem⟩ :=
    selectZero (r := a) (entry.mapped mapped ex.2) ex safe write align
      (by rw [arg]; exact access) (by rw [arg]; exact input) top (addr.trans ptr)
  dsimp only at matched rsp tg receiver mem
  subst pc out
  have entryPath := entry.trans test
  obtain ⟨⟨pc, c, out⟩, skip, ready, sp', g', array, arg', count, mem⟩ :=
    skipGrowth (CheckedTrace.mapped entryPath mapped ex.2) ex engine aligned receiver
      (zeroFrame_empty empty clear (r 1) (r 12))
  dsimp only at ready sp' g' array arg' count mem
  subst pc out
  have checked := entryPath.trans skip
  have off := (zeroFrame_framed m sp (r 1) (r 12) vm _ _ flag).trans disabled
  obtain ⟨⟨pc, d, out⟩, push, done, sp'', g'', mem⟩ :=
    pushZero (CheckedTrace.mapped checked mapped ex.2) ex code slot update aligned items first
      engineFlag slotFlag barrier off arg' array count
  dsimp only at done sp'' g'' mem
  subst pc out
  have path := checked.trans push
  have link := zeroReturn_link clear apart m (r 1) (r 12)
  obtain ⟨before, t, run, ret, last, dest, restored, same, heap, nil, zero⟩ :=
    leaveZero (CheckedTrace.mapped path mapped ex.2) ex (sp''.trans (sp'.trans rsp)) link even read
  exact ⟨before, t, path.trans run, ret, last, dest, restored.trans stack.symm,
    same.trans (g''.trans (g'.trans (tg.trans g))), nil, zero, heap⟩

end BtcLean.Impl.ISA.RV64.Execute
