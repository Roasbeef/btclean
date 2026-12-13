import BtcLean.Impl.ISA.X86.Lookup
import BtcLean.Impl.ISA.OneByte

/-!
  # A one-byte token in the x86-64 fork

  Execute the path from the selected width through the runtime barrier
  check. Both branches share the same publication and return code.

  Checked claims:
  * The cursor advances before the live flag selects the branch.
  * The common continuation publishes the opcode and clears the data slice.
  * With sufficient stack and a disabled barrier a width-one token
    gives a finite successful return and the represented next cursor.
-/

namespace BtcLean.Impl.ISA.X86.Next

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE store64 storeLE Apart DisjointRead
  readLE_store64)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.Btcd.RiscV.Tokenizer (ScriptView advanceCursor)
open BtcLean.Impl.Btcd.RiscV.OpcodeTable (width)
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 8192

private theorem zeroAdd (w : Word) : 0 + w = w := BitVec.zero_add w

private theorem narrow (n : Nat) (h : n < 2 ^ 32) :
    ((BitVec.ofNat 64 n).truncate 32).zeroExtend 64 = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.truncate, BitVec.zeroExtend]
  omega

private theorem returnTrue (cur : Nat → Word) (f : Flags) (m : Memory) (fs ra sp bp : Word)
    (mapped : Mapped btcdAMD64NextBase btcdAMD64Next m)
    (stack : cur 4 = frame sp)
    (saved : readLE m (sp - 8) 8 = bp) (caller : readLE m sp 8 = ra) :
    Finishes ⟨btcdAMD64NextBase + 161, cur, f, m, fs⟩
      (fun t => t.pc = ra ∧ t.regs 4 = sp + 8 ∧ t.regs 5 = bp ∧ t.regs 14 = cur 14 ∧
        t.fsBase = fs ∧ t.regs 46 = cur 46 ∧ t.regs 47 = cur 47 ∧ t.regs 0 = 1 ∧ t.mem = m) := by
  x86_block mapped
  simp only [stack, frame, ← BitVec.add_assoc, BitVec.sub_add_cancel]
  exact ⟨caller, trivial, saved⟩

/-- The common continuation publishes the new opcode, clears the
data slice and returns true with the saved caller state. -/
theorem finishOne (r : Nat → Word) (f : Flags) (m : Memory) (fs : Word)
    (ra sp bp : Word)
    (mapped : Mapped btcdAMD64NextBase btcdAMD64Next m)
    (text : DisjointRead (r 0) 88 btcdAMD64NextBase btcdAMD64Next.size)
    (slot : DisjointRead (r 0) 88 (sp - 8) 8) (ret : DisjointRead (r 0) 88 sp 8)
    (saved : readLE m (sp - 8) 8 = bp) (caller : readLE m sp 8 = ra)
    (stack : r 4 = frame sp) (low : r 46 = 0) (high : r 47 = 0) :
    Finishes ⟨btcdAMD64NextBase + 144, r, f, m, fs⟩
      (fun t => t.pc = ra ∧ t.regs 4 = sp + 8 ∧ t.regs 5 = bp ∧ t.regs 14 = r 14 ∧
        t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.regs 0 = 1 ∧
        t.mem = BtcLean.Impl.Btcd.RiscV.Tokenizer.publishOne m (r 0) (r 7)) := by
  x86_block mapped
  simp only [zeroAdd]
  have published := mapped_store (off := 40) (n := 8) (v := r 7) text (by decide) mapped
  x86_block published
  change r (16 + 2 * 15) = 0 at low
  change r (17 + 2 * 15) = 0 at high
  simp only [zeroAdd, low, high]
  have len := mapped_store (off := 56) (n := 8) (v := 0) text (by decide) published
  have cap := mapped_store (off := 64) (n := 8) (v := 0) text (by decide) len
  x86_block cap
  simp only [zeroAdd]
  have image := mapped_store (off := 48) (n := 8) (v := 0) text (by decide) cap
  have result := returnTrue r f _
    fs ra sp bp image stack ((published_read slot m (r 7)).trans saved)
    ((published_read ret m (r 7)).trans caller)
  change r 46 = 0 at low
  change r 47 = 0 at high
  rw [low, high] at result
  exact result

/-- A four-byte load fits in the low half of a register. -/
theorem readFour (m : Memory) (a : Word) :
    ((readLE m a 4).truncate 32).zeroExtend 64 = readLE m a 4 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  interval_cases i <;> simp [readLE]

/-- The linked flag test follows the cursor store. It branches to
publication for zero and to the three-word reservation otherwise. -/
theorem testOne (r : Nat → Word) (f : Flags) (m : Memory) (fs : Word)
    (pos : Nat)
    (mapped : Mapped btcdAMD64NextBase btcdAMD64Next m)
    (text : DisjointRead (r 0) 88 btcdAMD64NextBase btcdAMD64Next.size)
    (flag : DisjointRead (r 0) 88 btcdAMD64Barrier 4)
    (cursor : r 13 = ((BitVec.ofNat 64 pos).truncate 32).zeroExtend 64)
    (bound : pos + 1 < 2 ^ 31) :
    Arrives ⟨btcdAMD64NextBase + 104, r, f, m, fs⟩ (fun t =>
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
  have updated := mapped_store (off := 28) (n := 4) (v := BitVec.ofNat 64 pos + 1)
    text (by decide) mapped
  have addr : btcdAMD64NextBase + (111#64 + (7#64 + 0x83603a)) = btcdAMD64Barrier := by decide
  have read : DisjointRead (r 0 + 28) 4 btcdAMD64Barrier 4 := flag.storeField 28 4 (by decide)
  x86_block updated
  rw [addr, read.read_store, readFour,
    show ((0 : Word).truncate 32).zeroExtend 64 = 0 from rfl]
  simp only [beq_iff_eq]
  exact ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The memory after the entry spill, ordinal increment and cursor store. -/
def bumped (r : Nat → Word) (m : Memory) (pos : Nat) : Memory :=
  advanceCursor (advanced r m) (r 0) (BitVec.ofNat 64 pos)

/-- An in-range width-one opcode reaches the enabled call or the
common publication according to the original flag, with the correct
receiver, opcode record, stack and goroutine. -/
theorem arrives_one (r : Nat → Word) (f : Flags) (m : Memory) (fs data : Word)
    (bytes : List UInt8) (pos : Nat) (lt : pos < bytes.length) (bound : bytes.length < 2 ^ 31)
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
    Arrives ⟨btcdAMD64NextBase, r, f, m, fs⟩ (fun t =>
      t.pc = (if readLE m btcdAMD64Barrier 4 = 0 then btcdAMD64NextBase + 144
        else btcdAMD64NextBase + 120) ∧
      t.mem = bumped r m pos ∧ t.regs 4 = frame (r 4) ∧ t.regs 14 = r 14 ∧
      t.regs 0 = r 0 ∧ t.regs 7 = record btcdAMD64OpcodesBase bytes[pos] ∧
      t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47) := by
  have active := active_of_index view lt bound clear
  apply arrives_of_lookup r f m fs _ mapped stack code obj (fun h => (active h).elim)
  intro _ cur fl sp _ tok thread lo hi
  have mapped' : Mapped btcdAMD64NextBase btcdAMD64Next (advanced r m) :=
    mapped_store text (by decide) (mapped.afterStore 8 (r 5) code)
  have vals : ScriptView (advanced r m) (r 0) data bytes pos ∧
      LiveTables (advanced r m) btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase :=
    after_advance view live obj spill safe _ _
  obtain ⟨t, path, reached⟩ := lookup_selects_width cur fl _ fs data bytes pos lt
    (by omega) mapped' (by rw [tok]; exact vals.1) vals.2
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
  obtain ⟨last, run, branch, heap, segment, stack', goroutine, recv, opcode, l, h⟩ :=
    testOne regs flags _ fs pos mapped' (receiver.symm ▸ text) (receiver.symm ▸ flag)
      index (by omega)
  rw [same] at branch
  rw [receiver] at heap
  exact ⟨last, path.trans run, branch, heap, stack'.trans (sp'.trans sp),
    goroutine.trans (g.trans thread), recv.trans receiver, opcode.trans ptr,
    segment, l.trans (zeroL.trans lo), h.trans (zeroH.trans hi)⟩

/-- Before either branch, the entry spill, ordinal increment and cursor
store leave the caller's return state and any disjoint symbol intact. -/
theorem bumped_frame (r : Nat → Word) (m : Memory) (pos : Nat)
    {base : Word} {image : Array (BitVec 8)}
    (mapped : Mapped base image m)
    (code : Apart (r 4 - 8) base image.size)
    (obj : Apart (r 4 - 8) (r 0) 88)
    (text : DisjointRead (r 0) 88 base image.size)
    (ret : DisjointRead (r 0) 88 (r 4) 8) :
    Mapped base image (bumped r m pos) ∧
      readLE (bumped r m pos) (r 4 - 8) 8 = r 5 ∧
      readLE (bumped r m pos) (r 4) 8 = readLE m (r 4) 8 := by
  have mapped' : Mapped base image (advanced r m) :=
    mapped_store text (by decide) (mapped.afterStore 8 (r 5) code)
  have bp : readLE (advanced r m) (r 4 - 8) 8 = r 5 := by
    have keep : DisjointRead (r 0 + 32) 4 (r 4 - 8) 8 := obj.flip.storeField 32 4 (by decide)
    exact (keep.read_store _ _).trans (readLE_store64 ..)
  have ra : readLE (advanced r m) (r 4) 8 = readLE m (r 4) 8 := by
    have slot : Apart (r 4 - 8 + 0#64) (r 4 - 8 + 8) 8 :=
      DisjointRead.atOffsets _ (by decide)
    rw [BitVec.add_zero, BitVec.sub_add_cancel] at slot
    rw [advanced, read_advanced slot (ret.storeField 32 4 (by decide))]
  exact ⟨mapped_store text (by decide) mapped',
    ((obj.flip.storeField 28 4 (by decide)).read_store _ _).trans bp,
    ((ret.storeField 28 4 (by decide)).read_store _ _).trans ra⟩

/-- With the Go zero vector and disabled barrier, the fork publishes a
one-byte token, advances the represented cursor and ordinal and returns
to the saved PC with the caller's RBP and goroutine restored. -/
theorem returns_one_of_barrier_disabled (r : Nat → Word) (f : Flags) (m : Memory) (fs data : Word)
    (bytes : List UInt8) (pos : Nat) (lt : pos < bytes.length) (bound : bytes.length < 2 ^ 31)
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
    Finishes ⟨btcdAMD64NextBase, r, f, m, fs⟩ (fun t =>
      t.pc = readLE m (r 4) 8 ∧ t.regs 4 = r 4 + 8 ∧ t.regs 5 = r 5 ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = 0 ∧ t.regs 47 = 0 ∧ t.regs 0 = 1 ∧
      t.mem = oneMemory (advanced r m) (r 0) pos (record btcdAMD64OpcodesBase bytes[pos]) ∧
      OneResult m t.mem (r 0) data btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase
        bytes pos bytes[pos]) := by
  obtain ⟨⟨pc, u, flags, heap, segment⟩, path, eq, mem, sp, thread, tok, ptr, seg, lo, hi⟩ :=
    arrives_one r f m fs data bytes pos lt bound mapped stack code obj view live
      spill safe text clear flag noAlias one
  dsimp only at eq mem sp thread tok ptr seg lo hi
  rw [ite_eq_left disabled] at eq
  subst pc heap segment
  obtain ⟨next, bp, ra⟩ := bumped_frame r m pos mapped code obj text ret
  have run := finishOne u flags _ fs _ _ _ next (tok.symm ▸ text) (tok.symm ▸ obj.flip)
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
