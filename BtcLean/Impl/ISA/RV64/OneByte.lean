import BtcLean.Impl.ISA.RV64.Lookup
import BtcLean.Impl.ISA.OneByte

/-!
  # A one-byte token in the RV64 fork

  Execute the path from the selected width through the runtime barrier
  check. Both branches share the same publication and return code.

  Checked claims:
  * The cursor advances before the live flag selects the branch.
  * The common continuation publishes the opcode and clears the data slice.
  * With sufficient stack and a disabled barrier a width-one token
    gives a finite successful return and the represented next cursor.
-/

namespace BtcLean.Impl.ISA.RV64.Next

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Tokenizer (ScriptView advanceCursor)
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 8192

private theorem resume {pc : Word} {r : Nat → Word} {m : Memory} {post : State → Prop}
    (valid : Text.Mapped btcdRV64NextBase btcdRV64Next m)
    (run : Text.Mapped btcdRV64NextBase btcdRV64Next m → Finishes ⟨pc, r, m⟩ post) :
    Finishes ⟨pc, r, m⟩ post := run valid

local macro "publish " safe:ident : tactic =>
  `(tactic|
    (apply resume
     · apply mapped_store $safe
       · decide
       · assumption
     intro current
     rv_block current))

private theorem returnTrue (cur : Nat → Word) (m : Memory) (ra sp g : Word)
    (mapped : Text.Mapped btcdRV64NextBase btcdRV64Next m)
    (stack : cur 2 = frame sp) (thread : cur 27 = g)
    (saved : readLE m (frame sp) 8 = ra) (aligned : ra &&& ~~~1 = ra) :
    Finishes ⟨btcdRV64NextBase + 186, cur, m⟩ (fun t => t.pc = ra ∧ t.regs 1 = ra ∧
      t.regs 2 = sp ∧ t.regs 27 = g ∧ t.regs 10 = 1 ∧ t.mem = m) := by
  have restored : frame sp + 104 = sp := by
    unfold frame
    rw [BitVec.add_assoc]
    exact BitVec.add_zero sp
  rv_block mapped
  rw [stack, saved, restored, aligned]
  exact ⟨rfl, rfl, rfl, thread, trivial⟩

/-- The common continuation publishes the new opcode, clears the
data slice and returns true with the saved caller state. -/
theorem finishOne (r : Nat → Word) (m : Memory) (ra sp : Word)
    (mapped : Text.Mapped btcdRV64NextBase btcdRV64Next m)
    (text : DisjointRead (r 10) 88 btcdRV64NextBase btcdRV64Next.size)
    (slot : DisjointRead (r 10) 88 (frame sp) 8) (saved : readLE m (frame sp) 8 = ra)
    (stack : r 2 = frame sp) (aligned : ra &&& ~~~1 = ra) :
    Finishes ⟨btcdRV64NextBase + 170, r, m⟩ (fun t => t.pc = ra ∧ t.regs 1 = ra ∧
      t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 10 = 1 ∧
      t.mem = BtcLean.Impl.Btcd.RiscV.Tokenizer.publishOne m (r 10) (r 5)) := by
  rv_block mapped
  iterate 3 publish text
  apply returnTrue _ _ ra sp (r 27)
  · apply mapped_store text
    · decide
    · assumption
  · exact stack
  · rfl
  · exact (published_read slot m (r 5)).trans saved
  · exact aligned

/-- The linked flag test follows the cursor store. It branches to
publication for zero and to the three-word reservation otherwise. -/
theorem testOne (r : Nat → Word) (m : Memory) (pos : Nat)
    (mapped : Text.Mapped btcdRV64NextBase btcdRV64Next m)
    (text : DisjointRead (r 10) 88 btcdRV64NextBase btcdRV64Next.size)
    (flag : DisjointRead (r 10) 88 btcdRV64Barrier 4)
    (cursor : r 6 = BitVec.ofNat 64 pos) :
    Arrives ⟨btcdRV64NextBase + 128, r, m⟩ (fun t =>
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
  rv_block updated
  rw [addr, read.read_store]
  simp only [beq_iff_eq]
  exact ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The memory after the entry spill, ordinal increment and cursor store. -/
def bumped (r : Nat → Word) (m : Memory) (pos : Nat) : Memory :=
  advanceCursor (advanced r m) (r 10) (BitVec.ofNat 64 pos)

/-- An in-range width-one opcode reaches the enabled call or the
common publication according to the original flag, with the correct
receiver, opcode record, stack and goroutine. -/
theorem arrives_one (r : Nat → Word) (m : Memory) (data : Word)
    (bytes : List UInt8) (pos : Nat) (lt : pos < bytes.length) (bound : bytes.length < 2 ^ 31)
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
    Arrives ⟨btcdRV64NextBase, r, m⟩ (fun t =>
      t.pc = (if readLE m btcdRV64Barrier 4 = 0 then btcdRV64NextBase + 170
        else btcdRV64NextBase + 146) ∧
      t.mem = bumped r m pos ∧ t.regs 2 = frame (r 2) ∧ t.regs 27 = r 27 ∧
      t.regs 10 = r 10 ∧ t.regs 5 = record btcdRV64OpcodesBase bytes[pos]) := by
  have active := active_of_index view lt bound clear
  apply arrives_of_lookup r m _ mapped stack code obj (fun h => (active h).elim)
  intro _ cur sp tok thread
  have mapped' : Text.Mapped btcdRV64NextBase btcdRV64Next (advanced r m) :=
    mapped_store text (by decide) (mapped.afterStore 8 (r 1) code)
  have vals : ScriptView (advanced r m) (r 10) data bytes pos ∧
      LiveTables (advanced r m) btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase :=
    after_advance view live obj spill safe _ _
  obtain ⟨t, path, width⟩ := lookup_selects_width cur _ data bytes pos lt
    (by omega) mapped' (by rw [tok]; exact vals.1) vals.2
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
    testOne regs _ pos mapped' (receiver.symm ▸ text) (receiver.symm ▸ flag) index
  rw [same] at branch
  rw [receiver] at heap
  exact ⟨last, path.trans run, branch, heap, stack'.trans (sp'.trans sp),
    goroutine.trans (g.trans thread), recv.trans receiver, opcode.trans ptr⟩

/-- Before either branch, the entry spill, ordinal increment and cursor
store leave the caller's return state and any disjoint symbol intact. -/
theorem bumped_frame (r : Nat → Word) (m : Memory) (pos : Nat)
    {base : Word} {image : Array (BitVec 8)}
    (mapped : Text.Mapped base image m)
    (code : Apart (frame (r 2)) base image.size)
    (obj : Apart (frame (r 2)) (r 10) 88)
    (text : DisjointRead (r 10) 88 base image.size) :
    Text.Mapped base image (bumped r m pos) ∧
      readLE (bumped r m pos) (frame (r 2)) 8 = r 1 := by
  have mapped' : Text.Mapped base image (advanced r m) :=
    mapped_store text (by decide) (mapped.afterStore 8 (r 1) code)
  have ra : readLE (advanced r m) (frame (r 2)) 8 = r 1 := by
    have keep : DisjointRead (r 10 + 32) 4 (frame (r 2)) 8 := obj.flip.storeField 32 4 (by decide)
    exact (keep.read_store _ _).trans (readLE_store64 ..)
  exact ⟨mapped_store text (by decide) mapped',
    ((obj.flip.storeField 28 4 (by decide)).read_store _ _).trans ra⟩

/-- With a disabled Go barrier, the fork returns a one-byte token, advances
the represented cursor and ordinal and restores the caller's PC, stack and
goroutine. Memory is exactly the saved PC and the specified tokenizer writes. -/
theorem returns_one_of_barrier_disabled (r : Nat → Word) (m : Memory) (data : Word)
    (bytes : List UInt8) (pos : Nat) (lt : pos < bytes.length) (bound : bytes.length < 2 ^ 31)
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
    Finishes ⟨btcdRV64NextBase, r, m⟩ (fun t =>
      t.pc = r 1 ∧ t.regs 1 = r 1 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.regs 10 = 1 ∧
      t.mem = oneMemory (advanced r m) (r 10) pos (record btcdRV64OpcodesBase bytes[pos]) ∧
      OneResult m t.mem (r 10) data btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase
        bytes pos bytes[pos]) := by
  obtain ⟨⟨pc, u, heap⟩, path, eq, mem, sp, thread, tok, ptr⟩ :=
    arrives_one r m data bytes pos lt bound mapped stack code obj view live
      spill safe text clear flag noAlias one
  dsimp only at eq mem sp thread tok ptr
  rw [ite_eq_left disabled] at eq
  subst pc heap
  obtain ⟨next, ra⟩ := bumped_frame r m pos mapped code obj text
  have run := finishOne u _ _ _ next (tok.symm ▸ text) (tok.symm ▸ obj.flip) ra sp aligned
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
