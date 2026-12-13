import BtcLean.Impl.ISA.RV64.NextAccess
import BtcLean.Impl.ISA.RV64.OneByte

/-!
  # Permission checks for a width-one RV64 token

  The linked lookup reads the table pointer, probes the first byte
  of the table, reads a script byte and loads the selected width. With the
  write barrier off the token can be published directly into the receiver.

  Checked claims:
  * An in-bounds cursor selects the width in the live opcode table.
  * The width-one branch has a finite checked return and advances the
    cursor and ordinal while preserving the caller.
-/

namespace BtcLean.Impl.ISA.RV64.Next

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Tokenizer (ScriptView advanceCursor)
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 16384

variable {p : Permissions}

/-- The live width lookup reads the table pointer, the represented
script and the selected width word. It also probes the table's first byte. -/
def LookupAccess (p : Permissions) (data : Word) (size : Nat) (op : UInt8) : Prop :=
  DataAccess p.readable btcdRV64Slot 8 ∧ DataAccess p.readable btcdRV64OpcodesBase 1 ∧
  Span p.readable data size ∧
  DataAccess p.readable (record btcdRV64OpcodesBase op + 24) 8

/-- Lookup selects the record for the represented script byte and branches
on the width of the corresponding Lean token without writing memory. -/
theorem checked_width (r : Nat → Word) (m : Memory) (data : Word)
    (bytes : List UInt8) (pos : Nat) (lt : pos < bytes.length) (fit : bytes.length < 2 ^ 64)
    (ex : TextAccess p btcdRV64NextBase btcdRV64Next.size)
    (read : Span p.readable (r 10) 88) (aligned : (r 10).toNat % 8 = 0)
    (access : LookupAccess p data bytes.length bytes[pos])
    (mapped : Text.Mapped btcdRV64NextBase btcdRV64Next m)
    (view : ScriptView m (r 10) data bytes pos)
    (live : LiveTables m btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase) :
    CheckedArrives p ⟨btcdRV64NextBase + 74, r, m⟩
      (AtWidth r m data pos bytes.length bytes[pos]) := by
  let op := bytes[pos]
  have slot : btcdRV64NextBase + (74#64 + (0x79e000 + 0x416)) = btcdRV64Slot := by decide
  have byte : readLE m (data + BitVec.ofNat 64 pos) 1 = op.toBitVec.zeroExtend 64 := by
    rw [readByte, view.contents pos lt]
  rv_block mapped
  rw [slot, live.1, cursor_eq view, view.size, ite_eq_right (fun h =>
    Nat.not_le.mpr (in_bounds lt fit) (of_decide_eq_true h))]
  refine ⟨access.1, access.2.1, ?_⟩
  iterate 2 refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide), ?_⟩
  rv_block mapped
  rw [view.basePtr, byte, scale]
  have width := (live.2 op).2.1
  rw [record, BitVec.add_assoc] at width
  rw [width]
  refine ⟨⟨aligned, by simpa using read.field 0 8 (by decide)⟩, ?_⟩
  refine ⟨⟨Nat.mod_one _, access.2.2.1.field pos 1 lt⟩, ?_⟩
  have allowed := access.2.2.2
  rw [record, BitVec.add_assoc] at allowed
  refine ⟨allowed, ?_⟩
  refine ⟨_, .refl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have eq : OpcodeTable.width op + (-1) = 0 ↔ OpcodeTable.width op = 1 := by
    rw [BitVec.add_neg_eq_sub, BitVec.sub_eq_iff_eq_add]
    rfl
  by_cases one : OpcodeTable.width op = 1
  · rw [ite_eq_left one, ite_eq_right (fun h => bne_iff_ne.mp h (eq.mpr one))]
    rfl
  · rw [ite_eq_right one, ite_eq_left (bne_iff_ne.mpr (fun h => one (eq.mp h)))]
    rfl

/-- The linked flag test follows the cursor store. It branches to
publication for zero and to the three-word reservation otherwise. -/
theorem checked_testOne (r : Nat → Word) (m : Memory) (pos : Nat)
    (ex : TextAccess p btcdRV64NextBase btcdRV64Next.size)
    (write : Span p.writable (r 10) 88) (aligned : (r 10).toNat % 8 = 0)
    (barrier : DataAccess p.readable btcdRV64Barrier 4)
    (mapped : Text.Mapped btcdRV64NextBase btcdRV64Next m)
    (text : DisjointRead (r 10) 88 btcdRV64NextBase btcdRV64Next.size)
    (flag : DisjointRead (r 10) 88 btcdRV64Barrier 4)
    (cursor : r 6 = BitVec.ofNat 64 pos) :
    CheckedArrives p ⟨btcdRV64NextBase + 128, r, m⟩ (fun t =>
      t.pc = (if readLE m btcdRV64Barrier 4 = 0 then btcdRV64NextBase + 170
        else btcdRV64NextBase + 146) ∧
      t.mem = BtcLean.Impl.Btcd.RiscV.Tokenizer.advanceCursor m (r 10) (BitVec.ofNat 64 pos) ∧
      t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.regs 10 = r 10 ∧ t.regs 5 = r 5) := by
  have addr : btcdRV64NextBase + (134#64 + (0x7c3000 + 0x252)) = btcdRV64Barrier := by decide
  have read : DisjointRead (r 10 + 28) 4 btcdRV64Barrier 4 := flag.storeField 28 4 (by decide)
  rv_block mapped
  rw [cursor]
  have updated := mapped_store (off := 28) (n := 4) (v := BitVec.ofNat 64 pos + 1)
    text (by decide) mapped
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  rv_block updated
  rw [addr, read.read_store]
  simp only [beq_iff_eq]
  exact ⟨barrier, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem resumeChecked {pc : Word} {r : Nat → Word} {m : Memory} {post : State → Prop}
    (valid : Text.Mapped btcdRV64NextBase btcdRV64Next m)
    (run : Text.Mapped btcdRV64NextBase btcdRV64Next m → RunToRet (some p) ⟨pc, r, m⟩ post) :
    RunToRet (some p) ⟨pc, r, m⟩ post := run valid

local macro "publishChecked " safe:ident : tactic =>
  `(tactic|
    (apply resumeChecked
     · apply mapped_store $safe
       · decide
       · assumption
     intro current
     rv_block current))

private theorem checkedTrue (cur : Nat → Word) (m : Memory) (ra sp g : Word)
    (mapped : Text.Mapped btcdRV64NextBase btcdRV64Next m)
    (ex : TextAccess p btcdRV64NextBase btcdRV64Next.size)
    (reload : DataAccess p.readable (frame sp) 8)
    (stack : cur 2 = frame sp) (thread : cur 27 = g)
    (saved : readLE m (frame sp) 8 = ra) (aligned : ra &&& ~~~1 = ra) :
    RunToRet (some p) ⟨btcdRV64NextBase + 186, cur, m⟩ (fun t => t.pc = ra ∧ t.regs 1 = ra ∧
      t.regs 2 = sp ∧ t.regs 27 = g ∧ t.regs 10 = 1 ∧ t.mem = m) := by
  have restored : frame sp + 104 = sp := by
    unfold frame
    rw [BitVec.add_assoc]
    exact BitVec.add_zero sp
  have exec : Need (some p) (fun p => TextAccess p btcdRV64NextBase btcdRV64Next.size) :=
    Need.some.mpr ex
  rv_block mapped
  rw [stack, saved, restored, aligned]
  exact ⟨reload, rfl, rfl, rfl, thread, trivial⟩

/-- The common continuation publishes the new opcode, clears the
data slice and returns true with the saved caller state. -/
theorem checked_finishOne (r : Nat → Word) (m : Memory) (ra sp : Word)
    (mapped : Text.Mapped btcdRV64NextBase btcdRV64Next m)
    (ex : TextAccess p btcdRV64NextBase btcdRV64Next.size)
    (reload : DataAccess p.readable (frame sp) 8)
    (write : Span p.writable (r 10) 88) (addr : (r 10).toNat % 8 = 0)
    (text : DisjointRead (r 10) 88 btcdRV64NextBase btcdRV64Next.size)
    (slot : DisjointRead (r 10) 88 (frame sp) 8) (saved : readLE m (frame sp) 8 = ra)
    (stack : r 2 = frame sp) (aligned : ra &&& ~~~1 = ra) :
    RunToRet (some p) ⟨btcdRV64NextBase + 170, r, m⟩ (fun t => t.pc = ra ∧ t.regs 1 = ra ∧
      t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 10 = 1 ∧
      t.mem = BtcLean.Impl.Btcd.RiscV.Tokenizer.publishOne m (r 10) (r 5)) := by
  have exec : Need (some p) (fun p => TextAccess p btcdRV64NextBase btcdRV64Next.size) :=
    Need.some.mpr ex
  rv_block mapped
  iterate 3
    refine ⟨Spend.rvSlot write addr (by decide) (by decide) (by decide), ?_⟩
    publishChecked text
  refine ⟨Spend.rvSlot write addr (by decide) (by decide) (by decide), ?_⟩
  apply checkedTrue _ _ ra sp (r 27)
  · apply mapped_store text
    · decide
    · assumption
  · exact ex
  · exact reload
  · exact stack
  · rfl
  · exact (published_read slot m (r 5)).trans saved
  · exact aligned

/-- An in-range width-one opcode reaches the enabled call or the
common publication according to the original flag, with the correct
receiver, opcode record, stack and goroutine. -/
theorem checked_arrives_one (r : Nat → Word) (m : Memory) (data : Word)
    (bytes : List UInt8) (pos : Nat) (lt : pos < bytes.length) (bound : bytes.length < 2 ^ 31)
    (entry : EntryAccess p r) (access : LookupAccess p data bytes.length bytes[pos])
    (write : Span p.writable (r 10) 88) (barrier : DataAccess p.readable btcdRV64Barrier 4)
    (mapped : Text.Mapped btcdRV64NextBase btcdRV64Next m)
    (stack : (readLE m (r 27 + 16) 8).toNat < (r 2).toNat)
    (code : Apart (frame (r 2)) btcdRV64NextBase btcdRV64Next.size)
    (obj : Apart (frame (r 2)) (r 10) 88)
    (view : ScriptView m (r 10) data bytes pos)
    (live : LiveTables m btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase)
    (spill : OutsideTables (frame (r 2)) 8 data bytes.length
      btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase)
    (safe : OutsideTables (r 10) 88 data bytes.length
      btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase)
    (text : DisjointRead (r 10) 88 btcdRV64NextBase btcdRV64Next.size)
    (clear : readLE m (r 10 + 72) 8 = 0)
    (flag : DisjointRead (r 10) 88 btcdRV64Barrier 4)
    (noAlias : Apart (frame (r 2)) btcdRV64Barrier 4)
    (one : OpcodeTable.width bytes[pos] = 1) :
    CheckedArrives p ⟨btcdRV64NextBase, r, m⟩ (fun t =>
      t.pc = (if readLE m btcdRV64Barrier 4 = 0 then btcdRV64NextBase + 170
        else btcdRV64NextBase + 146) ∧
      t.mem = bumped r m pos ∧ t.regs 2 = frame (r 2) ∧ t.regs 27 = r 27 ∧
      t.regs 10 = r 10 ∧ t.regs 5 = record btcdRV64OpcodesBase bytes[pos]) := by
  have active := active_of_index view lt bound clear
  apply checked_of_lookup r m _ mapped stack code obj entry
    (fun _ => Spend.rvSlot write entry.aligned (by decide) (by decide) (by decide))
    (fun h => (active h).elim)
  intro _ cur sp tok thread
  have mapped' : Text.Mapped btcdRV64NextBase btcdRV64Next (advanced r m) :=
    mapped_store text (by decide) (mapped.afterStore 8 (r 1) code)
  have vals : ScriptView (advanced r m) (r 10) data bytes pos ∧
      LiveTables (advanced r m) btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase :=
    after_advance view live obj spill safe _ _
  obtain ⟨t, path, width⟩ := checked_width cur _ data bytes pos lt
    (by omega) entry.text (by rw [tok]; exact entry.read) (by rw [tok]; exact entry.aligned)
    access mapped' (by rw [tok]; exact vals.1) vals.2
  obtain ⟨pc, regs, mem⟩ := t
  obtain ⟨pc', mem', ptr, index, _, _, _, _, sp', arg, g⟩ := width
  change pc = _ at pc'
  change mem = _ at mem'
  rw [ite_eq_left one] at pc'
  subst pc mem
  have receiver : regs 10 = r 10 := arg.trans tok
  have same : readLE (advanced r m) btcdRV64Barrier 4 = readLE m btcdRV64Barrier 4 :=
    read_advanced noAlias (flag.storeField 32 4 (by decide)) _ _ _
  obtain ⟨last, run, branch, heap, stack', goroutine, recv, opcode⟩ :=
    checked_testOne regs _ pos entry.text (by rw [receiver]; exact write)
      (by rw [receiver]; exact entry.aligned) barrier mapped'
      (receiver.symm ▸ text) (receiver.symm ▸ flag) index
  rw [same] at branch
  rw [receiver] at heap
  exact ⟨last, path.trans run, branch, heap, stack'.trans (sp'.trans sp),
    goroutine.trans (g.trans thread), recv.trans receiver, opcode.trans ptr⟩

/-- A width-one token with the write barrier disabled gives a checked
return, advances both counters and preserves every other receiver field
apart from the opcode and its cleared data slice. -/
theorem checked_one (r : Nat → Word) (m : Memory) (data : Word)
    (bytes : List UInt8) (pos : Nat) (lt : pos < bytes.length) (bound : bytes.length < 2 ^ 31)
    (entry : EntryAccess p r) (access : LookupAccess p data bytes.length bytes[pos])
    (write : Span p.writable (r 10) 88) (barrier : DataAccess p.readable btcdRV64Barrier 4)
    (mapped : Text.Mapped btcdRV64NextBase btcdRV64Next m)
    (stack : (readLE m (r 27 + 16) 8).toNat < (r 2).toNat)
    (code : Apart (frame (r 2)) btcdRV64NextBase btcdRV64Next.size)
    (obj : Apart (frame (r 2)) (r 10) 88)
    (aligned : r 1 &&& ~~~1 = r 1)
    (view : ScriptView m (r 10) data bytes pos)
    (live : LiveTables m btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase)
    (spill : OutsideTables (frame (r 2)) 8 data bytes.length
      btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase)
    (safe : OutsideTables (r 10) 88 data bytes.length
      btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase)
    (text : DisjointRead (r 10) 88 btcdRV64NextBase btcdRV64Next.size)
    (clear : readLE m (r 10 + 72) 8 = 0)
    (flag : DisjointRead (r 10) 88 btcdRV64Barrier 4)
    (noAlias : Apart (frame (r 2)) btcdRV64Barrier 4)
    (disabled : readLE m btcdRV64Barrier 4 = 0)
    (one : OpcodeTable.width bytes[pos] = 1) :
    Returns p ⟨btcdRV64NextBase, r, m⟩ (fun t =>
      t.pc = r 1 ∧ t.regs 1 = r 1 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.regs 10 = 1 ∧
      t.mem = oneMemory (advanced r m) (r 10) pos (record btcdRV64OpcodesBase bytes[pos]) ∧
      OneResult m t.mem (r 10) data btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase
        bytes pos bytes[pos]) := by
  obtain ⟨⟨pc, u, heap⟩, path, eq, mem, sp, thread, tok, ptr⟩ :=
    checked_arrives_one r m data bytes pos lt bound entry access write barrier mapped
      stack code obj view live
      spill safe text clear flag noAlias one
  dsimp only at eq mem sp thread tok ptr
  rw [ite_eq_left disabled] at eq
  subst pc heap
  obtain ⟨next, ra⟩ := bumped_frame r m pos mapped code obj text
  have run := checked_finishOne u _ _ _ next entry.text entry.link
    (by rw [tok]; exact write) (by rw [tok]; exact entry.aligned) (tok.symm ▸ text)
    (tok.symm ▸ obj.flip) ra sp aligned
  obtain ⟨before, after, tail, last, step, retPC, link, rsp, goroutine, ok, out⟩ := run
  rw [tok, ptr] at out
  refine ⟨before, after, path.trans tail, last, step, retPC, link, rsp,
    goroutine.trans thread, ok, out, ?_⟩
  rw [out]
  have vals : ScriptView (advanced r m) (r 10) data bytes pos ∧
      LiveTables (advanced r m) btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase :=
    after_advance view live obj spill safe _ _
  apply one_result lt vals.1 vals.2 safe bound one (advanced_ordinal r m)
  have keep : Apart (frame (r 2)) (r 10 + 72) 8 := obj.field 72 8 (by decide)
  rw [advanced, read_advanced keep (DisjointRead.atOffsets _ (by decide))]
  exact clear

end BtcLean.Impl.ISA.RV64.Next
