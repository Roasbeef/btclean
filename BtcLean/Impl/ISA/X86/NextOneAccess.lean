import BtcLean.Impl.ISA.X86.NextAccess
import BtcLean.Impl.ISA.X86.OneByte

/-!
  # Permission checks for a width-one x86-64 token

  The linked lookup reads the table pointer, probes the table, then reads
  the script byte and the width in the selected record. With the write barrier off the
  tokenizer can publish the token directly.

  Checked claims:
  * An in-range cursor selects the width in the live opcode table.
  * A one-byte token returns true, advancing its cursor and ordinal
    and restoring the Go caller's registers.
-/

namespace BtcLean.Impl.ISA.X86.Next

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte store64 storeLE Apart DisjointRead
  readLE_store64)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.Btcd.RiscV.Tokenizer (ScriptView advanceCursor)
open BtcLean.Impl.Btcd.RiscV.OpcodeTable (width)
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64 (Permissions)

set_option maxRecDepth 16384

variable {p : Permissions}

/-- The lookup can read the linked table pointer, first table byte,
script bytes and width of the represented opcode. -/
def LookupAccess (p : Permissions) (data : Word) (size : Nat) (op : UInt8) : Prop :=
  UserSpan p.readable btcdAMD64Slot 8 ∧ UserSpan p.readable btcdAMD64OpcodesBase 1 ∧
  UserSpan p.readable data size ∧
  UserSpan p.readable (record btcdAMD64OpcodesBase op + 24) 8

private theorem zeroAdd (w : Word) : 0 + w = w := BitVec.zero_add w
private theorem addZero (w : Word) : w + 0 = w := BitVec.add_zero w

/-- Lookup selects the record for the represented script byte and branches
on the width of the corresponding Lean token without writing memory. -/
theorem checked_width (r : Nat → Word) (f : Flags) (m : Memory) (fs data : Word)
    (bytes : List UInt8) (pos : Nat) (lt : pos < bytes.length) (fit : bytes.length < 2 ^ 64)
    (ex : UserSpan p.executable btcdAMD64NextBase btcdAMD64Next.size)
    (read : UserSpan p.readable (r 0) 88) (access : LookupAccess p data bytes.length bytes[pos])
    (mapped : Mapped btcdAMD64NextBase btcdAMD64Next m)
    (view : ScriptView m (r 0) data bytes pos)
    (live : LiveTables m btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase) :
    CheckedArrives p ⟨btcdAMD64NextBase + 48, r, f, m, fs⟩
      (AtWidth r m fs data pos bytes.length bytes[pos]) := by
  let op := bytes[pos]
  have slot : btcdAMD64NextBase + (48#64 + (7#64 + 0x811091)) = btcdAMD64Slot := by decide
  have byte : readLE m (data + BitVec.ofNat 64 pos) 1 = op.toBitVec.zeroExtend 64 := by
    rw [readByte, view.contents pos lt]
  x86_block mapped
  simp only [slot, live.1, zeroAdd, view.size]
  refine ⟨access.1, by simpa using access.2.1, ?_⟩
  iterate 2 refine ⟨Spend.xSlot read (by decide), ?_⟩
  have narrow (x : BitVec 32) : ((x.zeroExtend 64).truncate 32) = x := by
    simp [BitVec.zeroExtend, BitVec.truncate]
  have bound := in_bounds lt fit
  have ne : BitVec.ofNat 64 bytes.length ≠ BitVec.ofNat 64 pos := by
    intro h
    rw [h] at bound
    exact Nat.lt_irrefl _ bound
  rw [narrow, cursor_eq view]
  simp only [decide_eq_false (Nat.not_lt.mpr (Nat.le_of_lt bound)), Bool.false_or,
    beq_iff_eq, ite_eq_right ne]
  x86_block mapped
  simp only [zeroAdd, addZero, view.basePtr, byte, scale]
  have wd := (live.2 op).2.1
  rw [record, BitVec.add_comm btcdAMD64OpcodesBase, BitVec.add_assoc] at wd
  rw [wd]
  refine ⟨by simpa using read.field 0 8 (by decide), access.2.2.1.field pos 1 (by omega), ?_⟩
  have widthRead := access.2.2.2
  rw [record, BitVec.add_comm btcdAMD64OpcodesBase, BitVec.add_assoc] at widthRead
  refine ⟨widthRead, by dsimp only; split <;> decide, _, .refl,
    ?_, rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl⟩
  · simp only [Bool.not_eq_true', beq_eq_false_iff_ne]
    by_cases one : width op = 1
    · rw [ite_eq_left one, ite_eq_right (fun h => h one)]
      rfl
    · rw [ite_eq_right one, ite_eq_left one]
      rfl
  · have low (x : BitVec 32) : ((x.signExtend 64).truncate 32) = x := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend, hi,
        (by omega : i < 64), decide_true, Bool.true_and, ite_true]
    rw [← cursor_eq view, low]
    rfl

private theorem narrow (n : Nat) (h : n < 2 ^ 32) :
    ((BitVec.ofNat 64 n).truncate 32).zeroExtend 64 = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.truncate, BitVec.zeroExtend]
  omega

private theorem checkedTrue (cur : Nat → Word) (f : Flags) (m : Memory) (fs ra sp bp : Word)
    (ex : UserSpan p.executable btcdAMD64NextBase btcdAMD64Next.size)
    (reload : UserSpan p.readable (sp - 8) 8) (link : UserSpan p.readable sp 8)
    (canonical : ra.toNat < 2 ^ 47)
    (mapped : Mapped btcdAMD64NextBase btcdAMD64Next m)
    (stack : cur 4 = frame sp)
    (saved : readLE m (sp - 8) 8 = bp) (caller : readLE m sp 8 = ra) :
    RunToRet (some p) ⟨btcdAMD64NextBase + 161, cur, f, m, fs⟩
      (fun t => t.pc = ra ∧ t.regs 4 = sp + 8 ∧ t.regs 5 = bp ∧ t.regs 14 = cur 14 ∧
        t.fsBase = fs ∧ t.regs 46 = cur 46 ∧ t.regs 47 = cur 47 ∧ t.regs 0 = 1 ∧ t.mem = m) := by
  have exec : Need (some p) (fun p => UserSpan p.executable btcdAMD64NextBase btcdAMD64Next.size) :=
    Need.some.mpr ex
  x86_block mapped
  simp only [stack, frame, ← BitVec.add_assoc, BitVec.sub_add_cancel]
  have target : (readLE m sp 8).toNat < 2 ^ 47 := by rwa [caller]
  exact ⟨reload, link, target, caller, trivial, saved⟩

/-- The common continuation publishes the new opcode, clears the
data slice and returns true with the saved caller state. -/
theorem checked_finishOne (r : Nat → Word) (f : Flags) (m : Memory) (fs : Word)
    (ra sp bp : Word)
    (ex : UserSpan p.executable btcdAMD64NextBase btcdAMD64Next.size)
    (reload : UserSpan p.readable (sp - 8) 8) (link : UserSpan p.readable sp 8)
    (canonical : ra.toNat < 2 ^ 47)
    (mapped : Mapped btcdAMD64NextBase btcdAMD64Next m)
    (write : UserSpan p.writable (r 0) 88)
    (text : DisjointRead (r 0) 88 btcdAMD64NextBase btcdAMD64Next.size)
    (slot : DisjointRead (r 0) 88 (sp - 8) 8) (ret : DisjointRead (r 0) 88 sp 8)
    (saved : readLE m (sp - 8) 8 = bp) (caller : readLE m sp 8 = ra)
    (stack : r 4 = frame sp) (low : r 46 = 0) (high : r 47 = 0) :
    RunToRet (some p) ⟨btcdAMD64NextBase + 144, r, f, m, fs⟩
      (fun t => t.pc = ra ∧ t.regs 4 = sp + 8 ∧ t.regs 5 = bp ∧ t.regs 14 = r 14 ∧
        t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.regs 0 = 1 ∧
        t.mem = BtcLean.Impl.Btcd.RiscV.Tokenizer.publishOne m (r 0) (r 7)) := by
  have exec : Need (some p) (fun p => UserSpan p.executable btcdAMD64NextBase btcdAMD64Next.size) :=
    Need.some.mpr ex
  x86_block mapped
  simp only [zeroAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have published := mapped_store (off := 40) (n := 8) (v := r 7) text (by decide) mapped
  x86_block published
  change r (16 + 2 * 15) = 0 at low
  change r (17 + 2 * 15) = 0 at high
  simp only [zeroAdd, low, high]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have len := mapped_store (off := 56) (n := 8) (v := 0) text (by decide) published
  have cap := mapped_store (off := 64) (n := 8) (v := 0) text (by decide) len
  x86_block cap
  simp only [zeroAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have image := mapped_store (off := 48) (n := 8) (v := 0) text (by decide) cap
  have result := checkedTrue r f _
    fs ra sp bp ex reload link canonical image stack ((published_read slot m (r 7)).trans saved)
    ((published_read ret m (r 7)).trans caller)
  change r 46 = 0 at low
  change r 47 = 0 at high
  rw [low, high] at result
  exact result

/-- The linked flag test follows the cursor store. It branches to
publication for zero and to the three-word reservation otherwise. -/
theorem checked_testOne (r : Nat → Word) (f : Flags) (m : Memory) (fs : Word)
    (pos : Nat)
    (ex : UserSpan p.executable btcdAMD64NextBase btcdAMD64Next.size)
    (write : UserSpan p.writable (r 0) 88) (barrier : UserSpan p.readable btcdAMD64Barrier 4)
    (mapped : Mapped btcdAMD64NextBase btcdAMD64Next m)
    (text : DisjointRead (r 0) 88 btcdAMD64NextBase btcdAMD64Next.size)
    (flag : DisjointRead (r 0) 88 btcdAMD64Barrier 4)
    (cursor : r 13 = ((BitVec.ofNat 64 pos).truncate 32).zeroExtend 64)
    (bound : pos + 1 < 2 ^ 31) :
    CheckedArrives p ⟨btcdAMD64NextBase + 104, r, f, m, fs⟩ (fun t =>
      t.pc = (if readLE m btcdAMD64Barrier 4 = 0 then btcdAMD64NextBase + 144
        else btcdAMD64NextBase + 120) ∧
      t.mem = BtcLean.Impl.Btcd.RiscV.Tokenizer.advanceCursor m (r 0) (BitVec.ofNat 64 pos) ∧
      t.fsBase = fs ∧ t.regs 4 = r 4 ∧ t.regs 14 = r 14 ∧ t.regs 0 = r 0 ∧
      t.regs 7 = r 7 ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47) := by
  x86_block mapped
  simp only [zeroAdd]
  have bump : BitVec.ofNat 64 pos + 1 = BitVec.ofNat 64 (pos + 1) :=
    BitVec.ofNat_add_ofNat pos 1
  rw [cursor, narrow pos (by omega), bump, narrow _ (by omega), ← bump]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have updated := mapped_store (off := 28) (n := 4) (v := BitVec.ofNat 64 pos + 1)
    text (by decide) mapped
  have addr : btcdAMD64NextBase + (111#64 + (7#64 + 0x83603a)) = btcdAMD64Barrier := by decide
  have read : DisjointRead (r 0 + 28) 4 btcdAMD64Barrier 4 := flag.storeField 28 4 (by decide)
  x86_block updated
  rw [addr, read.read_store, readFour,
    show ((0 : Word).truncate 32).zeroExtend 64 = 0 from rfl]
  simp only [beq_iff_eq]
  exact ⟨barrier, by dsimp only; split <;> decide, _, .refl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- An in-range width-one opcode reaches the enabled-barrier branch or the
common publication according to the original flag, with the correct
receiver, opcode record, stack and goroutine. -/
theorem checked_arrives_one (r : Nat → Word) (f : Flags) (m : Memory) (fs data : Word)
    (bytes : List UInt8) (pos : Nat) (lt : pos < bytes.length) (bound : bytes.length < 2 ^ 31)
    (access : EntryAccess p r)
    (write : UserSpan p.writable (r 0) 88)
    (table : LookupAccess p data bytes.length bytes[pos])
    (barrier : UserSpan p.readable btcdAMD64Barrier 4)
    (mapped : Mapped btcdAMD64NextBase btcdAMD64Next m)
    (stack : (readLE m (r 14 + 16) 8).toNat < (r 4).toNat)
    (code : Apart (r 4 - 8) btcdAMD64NextBase btcdAMD64Next.size)
    (obj : Apart (r 4 - 8) (r 0) 88)
    (view : ScriptView m (r 0) data bytes pos)
    (live : LiveTables m btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase)
    (spill : OutsideTables (r 4 - 8) 8 data bytes.length
      btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase)
    (safe : OutsideTables (r 0) 88 data bytes.length
      btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase)
    (text : DisjointRead (r 0) 88 btcdAMD64NextBase btcdAMD64Next.size)
    (clear : readLE m (r 0 + 72) 8 = 0)
    (flag : DisjointRead (r 0) 88 btcdAMD64Barrier 4)
    (noAlias : Apart (r 4 - 8) btcdAMD64Barrier 4)
    (one : width bytes[pos] = 1) :
    CheckedArrives p ⟨btcdAMD64NextBase, r, f, m, fs⟩ (fun t =>
      t.pc = (if readLE m btcdAMD64Barrier 4 = 0 then btcdAMD64NextBase + 144
        else btcdAMD64NextBase + 120) ∧
      t.mem = bumped r m pos ∧ t.regs 4 = frame (r 4) ∧ t.regs 14 = r 14 ∧
      t.regs 0 = r 0 ∧ t.regs 7 = record btcdAMD64OpcodesBase bytes[pos] ∧
      t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47) := by
  have active := active_of_index view lt bound clear
  apply checked_of_lookup r f m fs _ mapped stack code obj access
    (fun _ => Spend.xSlot write (by decide)) (fun h => (active h).elim)
  intro _ cur fl sp _ tok thread lo hi
  have mapped' : Mapped btcdAMD64NextBase btcdAMD64Next (advanced r m) :=
    mapped_store text (by decide) (mapped.afterStore 8 (r 5) code)
  have vals : ScriptView (advanced r m) (r 0) data bytes pos ∧
      LiveTables (advanced r m) btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase :=
    after_advance view live obj spill safe _ _
  obtain ⟨user, t, path, reached⟩ := checked_width cur fl _ fs data bytes pos lt
    (by omega) access.text (by rw [tok]; exact access.read) table mapped'
    (by rw [tok]; exact vals.1) vals.2
  obtain ⟨pc, regs, flags, mem, fs'⟩ := t
  obtain ⟨pc', mem', base, ptr, _, _, index, _, _, sp', _, arg, g, zeroL, zeroH, _⟩ := reached
  change pc = _ at pc'
  change mem = _ at mem'
  change fs' = _ at base
  rw [ite_eq_left one] at pc'
  subst pc mem fs'
  have receiver : regs 0 = r 0 := arg.trans tok
  have same : readLE (advanced r m) btcdAMD64Barrier 4 = readLE m btcdAMD64Barrier 4 :=
    read_advanced noAlias (flag.storeField 32 4 (by decide)) _ _ _
  obtain ⟨_, last, run, branch, heap, segment, stack', goroutine, recv, opcode, l, h⟩ :=
    checked_testOne regs flags _ fs pos access.text (by rw [receiver]; exact write) barrier
      mapped' (receiver.symm ▸ text) (receiver.symm ▸ flag)
      index (by omega)
  rw [same] at branch
  rw [receiver] at heap
  exact ⟨user, last, path.trans run, branch, heap, stack'.trans (sp'.trans sp),
    goroutine.trans (g.trans thread), recv.trans receiver, opcode.trans ptr,
    segment, l.trans (zeroL.trans lo), h.trans (zeroH.trans hi)⟩

/-- With the Go zero vector and disabled barrier, the fork publishes a
one-byte token, advances the represented cursor and ordinal and returns
to the saved PC with the caller's RBP and goroutine restored. -/
theorem checked_one (r : Nat → Word) (f : Flags) (m : Memory) (fs data : Word)
    (bytes : List UInt8) (pos : Nat) (lt : pos < bytes.length) (bound : bytes.length < 2 ^ 31)
    (access : EntryAccess p r)
    (write : UserSpan p.writable (r 0) 88)
    (table : LookupAccess p data bytes.length bytes[pos])
    (barrier : UserSpan p.readable btcdAMD64Barrier 4)
    (canonical : (readLE m (r 4) 8).toNat < 2 ^ 47)
    (mapped : Mapped btcdAMD64NextBase btcdAMD64Next m)
    (stack : (readLE m (r 14 + 16) 8).toNat < (r 4).toNat)
    (code : Apart (r 4 - 8) btcdAMD64NextBase btcdAMD64Next.size)
    (obj : Apart (r 4 - 8) (r 0) 88)
    (view : ScriptView m (r 0) data bytes pos)
    (live : LiveTables m btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase)
    (spill : OutsideTables (r 4 - 8) 8 data bytes.length
      btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase)
    (safe : OutsideTables (r 0) 88 data bytes.length
      btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase)
    (text : DisjointRead (r 0) 88 btcdAMD64NextBase btcdAMD64Next.size)
    (clear : readLE m (r 0 + 72) 8 = 0)
    (flag : DisjointRead (r 0) 88 btcdAMD64Barrier 4)
    (noAlias : Apart (r 4 - 8) btcdAMD64Barrier 4)
    (disabled : readLE m btcdAMD64Barrier 4 = 0)
    (low : r 46 = 0) (high : r 47 = 0) (ret : DisjointRead (r 0) 88 (r 4) 8)
    (one : width bytes[pos] = 1) :
    Returns p ⟨btcdAMD64NextBase, r, f, m, fs⟩ (fun t =>
      t.pc = readLE m (r 4) 8 ∧ t.regs 4 = r 4 + 8 ∧ t.regs 5 = r 5 ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = 0 ∧ t.regs 47 = 0 ∧ t.regs 0 = 1 ∧
      t.mem = oneMemory (advanced r m) (r 0) pos (record btcdAMD64OpcodesBase bytes[pos]) ∧
      OneResult m t.mem (r 0) data btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase
        bytes pos bytes[pos]) := by
  obtain ⟨_, ⟨pc, u, flags, heap, segment⟩, path, eq, mem, sp, thread, tok, ptr, seg, lo, hi⟩ :=
    checked_arrives_one r f m fs data bytes pos lt bound access write table barrier
      mapped stack code obj view live
      spill safe text clear flag noAlias one
  dsimp only at eq mem sp thread tok ptr seg lo hi
  rw [ite_eq_left disabled] at eq
  subst pc heap segment
  obtain ⟨next, bp, ra⟩ := bumped_frame r m pos mapped code obj text ret
  have run := checked_finishOne u flags _ fs _ _ _ access.text access.saved access.link
    canonical next (by rw [tok]; exact write) (tok.symm ▸ text) (tok.symm ▸ obj.flip)
    (tok.symm ▸ ret) bp ra sp (lo.trans low) (hi.trans high)
  obtain ⟨before, after, tail, last, step, retPC, rsp, rbp, goroutine, tls, l, h, ok, out⟩ := run
  rw [tok, ptr] at out
  refine ⟨before, after, path.trans tail, last, step, retPC, rsp, rbp, goroutine.trans thread,
    tls, l.trans (lo.trans low), h.trans (hi.trans high), ok, out, ?_⟩
  rw [out]
  have vals : ScriptView (advanced r m) (r 0) data bytes pos ∧
      LiveTables (advanced r m) btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase :=
    after_advance view live obj spill safe _ _
  apply one_result lt vals.1 vals.2 safe bound one (advanced_ordinal r m)
  have keep : Apart (r 4 - 8) (r 0 + 72) 8 := obj.field 72 8 (by decide)
  rw [advanced, read_advanced keep (DisjointRead.atOffsets _ (by decide))]
  exact clear

end BtcLean.Impl.ISA.X86.Next
