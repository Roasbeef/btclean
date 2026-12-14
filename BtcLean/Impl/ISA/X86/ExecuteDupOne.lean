import BtcLean.Impl.ISA.X86.ExecuteDupFrame
import BtcLean.Impl.ISA.X86.ExecutePushFrame

/-!
  # The x86-64 return from DupN with count one

  The dispatcher calls the stack helper with a single requested
  copy. The engine and stack allocation supply the original item
  and room for one more. The write barrier is disabled.

  Checked claims:
  * The helper returns a nil error to the linked OP_DUP continuation.
  * Both slots point at the old top's original bytes with unchanged
    lengths and capacities. The update may reach depth 1001 before
    Step checks the depth limit.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {sp vm fs main ptr len cap : Word} {d : Nat}


variable {bp stack data : Word} {size slots : Nat}

/-- The final nil return pops the original BP and the exact link
to the instruction after the OP_DUP call. -/
theorem leaveDup (mapped : Mapped btcdAMD64DupNBase btcdAMD64DupN m)
    (ex : UserSpan p.executable btcdAMD64DupNBase btcdAMD64DupN.size)
    (read : UserSpan p.readable sp 148) (top : r 4 = sp)
    (saved : readLE m (sp + 120#64) 8 = bp)
    (link : readLE m (sp + 128#64) 8 = btcdAMD64DispatchOpcodeBase + 1264) :
    RunToRet (some p) ⟨btcdAMD64DupNBase + 488, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64DispatchOpcodeBase + 1264 ∧ t.regs 4 = sp + 136 ∧ t.regs 5 = bp ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.mem = m ∧ t.regs 0 = 0 ∧ t.regs 3 = 0) := by
  have access : Need (some p)
      (fun p => UserSpan p.executable btcdAMD64DupNBase btcdAMD64DupN.size) :=
    Need.some.mpr ex
  x86_block mapped
  simp only [top, BitVec.reduceAdd]
  have target : (readLE m (sp + 128#64) 8).toNat < 2 ^ 47 := by rw [link]; decide
  exact ⟨Spend.xSlot read (by decide), Spend.xSlot read (by decide), target, link, rfl, saved⟩

/-- DupN(1) on a nonempty legal stack with spare capacity and the
write barrier off appends the identical slice and returns nil. The
memory result includes every spill and the original stack slot. -/
theorem dupOne (bound : d + 1 ≤ 1000)
    (mapped : Mapped btcdAMD64DupNBase btcdAMD64DupN m)
    (ex : UserSpan p.executable btcdAMD64DupNBase btcdAMD64DupN.size)
    (space : PushSpace p stack vm main data size (d + 1) slots)
    (frame : UserSpan p.readable sp 148) (write : UserSpan p.writable sp 148)
    (clear : DisjointRead sp 148 vm 440) (array : DisjointRead sp 148 main (24 * slots))
    (flag : DisjointRead sp 148 btcdAMD64Barrier 4)
    (read : UserSpan p.readable vm 440) (items : UserSpan p.readable main (24 * slots))
    (barrier : UserSpan p.readable btcdAMD64Barrier 4)
    (top : r 4 = sp + 128)
    (guard : UserSpan p.readable (r 14 + 16) 8)
    (room : (readLE m (r 14 + 16) 8).toNat < (sp + 128).toNat)
    (recv : r 0 = vm + 288) (one : r 3 = 1)
    (disabled : readLE m btcdAMD64Barrier 4 = 0)
    (head : SliceAt m (vm + 288) main (word (d + 1)) (word slots))
    (slice : SliceAt m (StackPush.slot main d) ptr len cap)
    (link : readLE m (sp + 128) 8 = btcdAMD64DispatchOpcodeBase + 1264) :
    Returns p ⟨btcdAMD64DupNBase, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64DispatchOpcodeBase + 1264 ∧ t.regs 4 = sp + 136 ∧ t.regs 5 = r 5 ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.regs 0 = 0 ∧ t.regs 3 = 0 ∧ t.mem = dupMemory m sp vm (r 5) main d ptr len cap ∧
      SliceAt t.mem (vm + 288) main (word (d + 2)) (word slots) ∧
      SliceAt t.mem (StackPush.slot main d) ptr len cap ∧
      SliceAt t.mem (StackPush.slot main (d + 1)) ptr len cap) := by
  obtain ⟨_, ⟨pc, a, fa, ma, sa⟩, entry, start, rsp, _, g, seg, lo, hi, v, left, n, mem⟩ :=
    dupEnter (f := f) (fs := fs) mapped ex (missesText write ex) write top guard room recv one
  dsimp only at start rsp g seg lo hi v left n mem
  subst pc ma sa
  have fits := space.fits
  have prev : 24 * d + 24 ≤ 24 * slots := by omega
  have gap := array.field (24 * d) 24 prev
  have hdr := dupSpills_keep (clear.field 288 24 (by decide)) head vm (r 5)
  have item := dupSpills_keep gap slice vm (r 5)
  have image := Eval.preserve entry mapped ex
  obtain ⟨_, ⟨pc, b, fb, mb, sb⟩, peek, next, rsp', _, g', seg', lo', hi', addr, copies,
      val, size, cap', depth, dst, mem⟩ :=
    dupLoad (f := fa) (fs := fs) image ex read (items.field _ _ prev) hdr item
      v n bound space.room space.bound.2
  dsimp only at next rsp' g' seg' lo' hi' addr copies val size cap' depth dst mem
  subst pc mb sb
  have fresh := space.items.field _ _ fits
  have off := (dupSpills_framed m sp vm (r 5) _ _ flag).trans disabled
  obtain ⟨_, ⟨pc, c, fc, mc, sc⟩, append, endAt, rsp'', _, g'', seg'', lo'', hi'', mem⟩ :=
    dupStore (f := fb) (fs := fs) image ex (missesText space.write ex) (missesText fresh ex)
      space.write fresh space.flag (space.slotFlag.storeField _ _ fits) barrier off addr
      (copies.trans left) dst depth val size cap'
  dsimp only at endAt rsp'' g'' seg'' lo'' hi'' mem
  subst pc mc sc
  have path := entry.trans (peek.trans append)
  have outside := (array.field _ _ fits).flip
  obtain ⟨saved, dest⟩ := dupLinks clear outside link (r 5) ptr len cap
  obtain ⟨before, t, trace, decode, last, back, sp', bp', thread, tls, l, h, same, nil, zero⟩ :=
    leaveDup (f := fc) (fs := fs) (Eval.preserve path mapped ex) ex frame
      (rsp''.trans (rsp'.trans rsp)) saved dest
  refine ⟨before, t, path.trans trace, decode, last, back, sp', bp',
    thread.trans (g''.trans (g'.trans g)), tls, l.trans (lo''.trans (lo'.trans lo)),
    h.trans (hi''.trans (hi'.trans hi)), nil, zero, same, ?_⟩
  rw [same]
  exact dupFields clear gap space.away head slice space.room space.bound.1 (r 5)

end BtcLean.Impl.ISA.X86.Execute
