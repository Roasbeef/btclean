import BtcLean.Impl.ISA.X86.Direct
import BtcLean.Impl.ISA.Push

/-!
  # Successful x86-64 direct pushes

  After the bounds check the linked Go code reloads the selected
  record, checks the payload slice and reads the runtime flag again.

  Checked claims:
  * With the barrier disabled, a complete OP_DATA_1 through OP_DATA_75
    returns true, advances the cursor and publishes the Lean payload.
    The trace starts at Next and returns to the saved caller PC.
-/

namespace BtcLean.Impl.ISA.X86.Next

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE store64 Apart DisjointRead
  readLE_store64 read_after_spill)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 8192

private theorem zeroAdd (w : Word) : 0 + w = w := BitVec.zero_add w
private theorem addZero (w : Word) : w + 0 = w := BitVec.add_zero w

private theorem narrow (n : Nat) (h : n < 2 ^ 32) :
    ((word n).truncate 32).zeroExtend 64 = word n := by
  apply BitVec.eq_of_toNat_eq
  simp [word, BitVec.truncate, BitVec.zeroExtend]
  omega

private theorem returnPush (cur : Nat → Word) (f : Flags) (m : Memory) (fs ra sp bp : Word)
    (mapped : Mapped btcdAMD64NextBase btcdAMD64Next m)
    (stack : cur 4 = frame sp)
    (saved : readLE m (sp - 8) 8 = bp) (caller : readLE m sp 8 = ra) :
    Finishes ⟨btcdAMD64NextBase + 327, cur, f, m, fs⟩
      (fun t => t.pc = ra ∧ t.regs 4 = sp + 8 ∧ t.regs 5 = bp ∧ t.regs 14 = cur 14 ∧
        t.fsBase = fs ∧ t.regs 46 = cur 46 ∧ t.regs 47 = cur 47 ∧ t.regs 0 = 1 ∧ t.mem = m) := by
  x86_block mapped
  simp only [stack, frame, ← BitVec.add_assoc, BitVec.sub_add_cancel]
  exact ⟨caller, trivial, saved⟩

private theorem publishDirect (r : Nat → Word) (f : Flags) (m : Memory) (fs data : Word)
    (pos size cap n : Nat) (ra sp bp : Word)
    (mapped : Mapped btcdAMD64NextBase btcdAMD64Next m)
    (text : DisjointRead (r 0) 88 btcdAMD64NextBase btcdAMD64Next.size)
    (slot : DisjointRead (r 0) 88 (sp - 8) 8) (ret : DisjointRead (r 0) 88 sp 8)
    (saved : readLE m (sp - 8) 8 = bp) (caller : readLE m sp 8 = ra)
    (stack : r 4 = frame sp)
    (flag : DisjointRead (r 0) 88 btcdAMD64Barrier 4)
    (disabled : readLE m btcdAMD64Barrier 4 = 0)
    (table : DisjointRead (r 0) 88 (r 7 + 24) 8)
    (reload : readLE m (r 7 + 24) 8 = word (n + 1))
    (ptr : r 3 + r 2 = r 7)
    (lt : pos < size) (fits : size ≤ cap) (bound : cap < 2 ^ 63)
    (limit : size < 2 ^ 31) (full : n ≤ size - (pos + 1))
    (cursor : r 13 = ((word pos).truncate 32).zeroExtend 64)
    (base : r 1 = data) (index : r 8 = word pos)
    (len : r 6 = word (n + 1)) (space : r 9 = word (cap - pos)) :
    Finishes ⟨btcdAMD64NextBase + 211, r, f, m, fs⟩
      (fun t => t.pc = ra ∧ t.regs 4 = sp + 8 ∧ t.regs 5 = bp ∧ t.regs 14 = r 14 ∧
        t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.regs 0 = 1 ∧
        t.mem = pushMemory m (r 0) (r 7) data (pos + 1) n cap) := by
  have add : word (n + 1) + word pos = word (pos + 1 + n) := by
    rw [word, word, word, ← BitVec.ofNat_add]
    congr 1
    omega
  x86_block mapped
  simp only [zeroAdd, cursor, len, narrow pos (by omega), add, narrow (pos + 1 + n) (by omega)]
  have updated := mapped_store (off := 28) (n := 4) (v := word (pos + 1 + n))
    text (by decide) mapped
  x86_block updated
  have addr : btcdAMD64NextBase + (217#64 + (7#64 + 0x835fd0)) = btcdAMD64Barrier := by decide
  have read : DisjointRead (r 0 + 28) 4 btcdAMD64Barrier 4 := flag.storeField 28 4 (by decide)
  rw [addr, read.read_store, disabled, ite_eq_left (by decide)]
  x86_block updated
  simp only [zeroAdd]
  have published : Mapped btcdAMD64NextBase btcdAMD64Next
      (setOpcode m (r 0) (r 7) (pos + 1 + n)) := mapped_store text (by decide) updated
  x86_block published
  obtain ⟨upper, lower⟩ := slice_bounds lt fits bound full
  have address : r 3 + (r 2 + 24) = r 7 + 24 := by rw [← BitVec.add_assoc, ptr]
  simp only [zeroAdd, address, read_opcode table, reload, space]
  have pass : (decide ((word (n + 1)).toNat < (word (cap - pos)).toNat) ||
      word (n + 1) == word (cap - pos)) = true := by
    simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
    exact (Nat.lt_or_eq_of_le upper).imp_right BitVec.eq_of_toNat_eq
  rw [pass, ite_eq_right (by decide)]
  x86_block published
  change (1 : Word).toNat ≤ (word (n + 1)).toNat at lower
  rw [ite_eq_right (fun h => Nat.not_lt.mpr lower (of_decide_eq_true h))]
  x86_block published
  have pred : word (n + 1) - 1 = word n := by
    rw [← BitVec.add_neg_eq_sub, word_pred]
  simp only [zeroAdd, pred]
  have sized := mapped_store (off := 56) (n := 8) (v := word n) text (by decide) published
  x86_block sized
  have rem : word (cap - pos) + (-1) = word (cap - (pos + 1)) := by
    rw [BitVec.add_neg_eq_sub, ← Nat.sub_sub]
    exact word_sub (by omega : 1 ≤ cap - pos)
  simp only [zeroAdd, space, rem]
  let op := setOpcode m (r 0) (r 7) (pos + 1 + n)
  have lengths : Mapped btcdAMD64NextBase btcdAMD64Next
      (setLengths op (r 0) n (cap - (pos + 1))) := mapped_store text (by decide) sized
  x86_block lengths
  have second : btcdAMD64NextBase + (290#64 + (4#64 + (4#64 + (7#64 + 0x835f7f)))) =
      btcdAMD64Barrier := by decide
  have off : readLE op btcdAMD64Barrier 4 = 0 := (read_opcode flag m _ _).trans disabled
  rw [second, read_lengths flag, off, ite_eq_left (by decide)]
  x86_block lengths
  simp only [zeroAdd, addZero, base, index]
  rw [show word pos + 1 = word (pos + 1) from BitVec.ofNat_add_ofNat pos 1]
  apply returnPush _ _ _ fs ra sp bp
  · exact mapped_store text (by decide) lengths
  · exact stack
  · exact (read_push slot m (r 7) data (pos + 1) n cap).trans saved
  · exact (read_push ret m (r 7) data (pos + 1) n cap).trans caller

private theorem prepend {s t : State} {post : State → Prop}
    (path : Reaches s t) (tail : Finishes t post) : Finishes s post := by
  obtain ⟨before, after, run, ok⟩ := tail
  exact ⟨before, after, path.trans run, ok⟩

/-- For any complete direct push at a live cursor, with sufficient stack
and a disabled write barrier, Next returns true. The new data slice
points to the payload read by Token.read and the cursor skips it. -/
theorem returns_direct (r : Nat → Word) (f : Flags) (m : Memory) (fs data : Word)
    (bytes : List UInt8) (pos cap : Nat) (lt : pos < bytes.length) (bound : bytes.length < 2 ^ 31)
    (fits : bytes.length ≤ cap) (limit : cap < 2 ^ 63)
    (mapped : Mapped btcdAMD64NextBase btcdAMD64Next m)
    (stack : (readLE m (r 14 + 16) 8).toNat < (r 4).toNat)
    (ret : DisjointRead (r 0) 88 (r 4) 8)
    (input : Input m (r 0) data btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase
      btcdAMD64Barrier bytes pos cap)
    (link : StackSlot (r 4 - 8) (r 0) data btcdAMD64Slot btcdAMD64OpcodesBase
      btcdAMD64SuccessBase btcdAMD64Barrier bytes.length)
    (spill : StackSlot (frame (r 4) + 120) (r 0) data btcdAMD64Slot btcdAMD64OpcodesBase
      btcdAMD64SuccessBase btcdAMD64Barrier bytes.length)
    (safe : OutsideTables (r 0) 88 data bytes.length
      btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase)
    (flag : DisjointRead (r 0) 88 btcdAMD64Barrier 4)
    (code : Apart (r 4 - 8) btcdAMD64NextBase btcdAMD64Next.size)
    (text : DisjointRead (r 0) 88 btcdAMD64NextBase btcdAMD64Next.size)
    (extra : Apart (frame (r 4) + 120) btcdAMD64NextBase btcdAMD64Next.size)
    (lo : 1 ≤ bytes[pos].toNat) (small : bytes[pos].toNat ≤ 75)
    (full : bytes[pos].toNat ≤ bytes.length - (pos + 1)) :
    let op := bytes[pos]
    let heap := store64 (advanced r m) (frame (r 4) + 120) (r 0)
    Finishes ⟨btcdAMD64NextBase, r, f, m, fs⟩ (fun t =>
      t.pc = readLE m (r 4) 8 ∧ t.regs 4 = r 4 + 8 ∧ t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧
      t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.regs 0 = 1 ∧
      t.mem = pushMemory heap (r 0) (record btcdAMD64OpcodesBase op) data (pos + 1) op.toNat cap ∧
      PushResult m t.mem (r 0) data btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase
        btcdAMD64Barrier bytes pos cap (pos + 1) op.toNat op) := by
  dsimp only
  apply returns_of_width r f m fs data bytes pos lt (by omega) _ mapped stack code link.1
    input.view input.live link.2.1 safe text (active_of_index input.view lt bound input.clear)
  intro cur t sp bp tok thread loV hiV width
  have first : Mapped btcdAMD64NextBase btcdAMD64Next (advanced r m) :=
    mapped_store text (by decide) (mapped.afterStore 8 (r 5) code)
  have now : Input (advanced r m) (r 0) data btcdAMD64Slot btcdAMD64OpcodesBase
      btcdAMD64SuccessBase btcdAMD64Barrier bytes pos cap := input.advanced link safe flag _ _
  obtain ⟨⟨pc, regs, flags, heap, fs'⟩, path, branch⟩ :=
    direct_bounds width lo small lt cap fits limit
    (by rw [tok]; exact now.capacity) first (by rw [sp]; exact extra)
    (by rw [sp, tok]; exact spill.1)
  apply prepend path
  unfold AtDirect at branch
  simp only [sp, bp, tok, thread, loV, hiV, ite_eq_left full] at branch
  obtain ⟨rfl, rfl, rfl, ptr, index, space, _, cursor, data', wd, tableBase, scaled, stack',
    _, receiver, g, low, high⟩ := branch
  let mem := store64 (advanced r m) (frame (r 4) + 120) (r 0)
  have ready := now.spill spill (r 0)
  have image : Mapped btcdAMD64NextBase btcdAMD64Next mem := first.afterStore 8 _ extra
  have slot : frame (r 4) + 120 = r 4 + 8 := by
    unfold frame
    bv_decide
  have rbp : readLE mem (r 4 - 8) 8 = r 5 := by
    have gap : Apart (r 4 + 8) (r 4 + (-8)) 8 := DisjointRead.atOffsets _ (by decide)
    rw [BitVec.add_neg_eq_sub] at gap
    have keep : DisjointRead (r 0 + 32) 4 (r 4 - 8) 8 := link.1.flip.storeField 32 4 (by decide)
    unfold mem
    rw [slot]
    exact (gap.read_store _ _).trans ((keep.read_store _ _).trans (readLE_store64 ..))
  have ra : readLE mem (r 4) 8 = readLE m (r 4) 8 := by
    have gap : Apart (r 4 + 8) (r 4 + 0#64) 8 := DisjointRead.atOffsets _ (by decide)
    have apart : Apart (r 4 + (-8)) (r 4 + 0#64) 8 := DisjointRead.atOffsets _ (by decide)
    rw [BitVec.add_zero] at gap apart
    rw [BitVec.add_neg_eq_sub] at apart
    unfold mem
    rw [slot, read_after_spill _ _ _ _ _ gap, advanced,
      read_advanced apart (ret.storeField 32 4 (by decide))]
  have table : DisjointRead (regs 0) 88 (regs 7 + 24) 8 := by
    rw [receiver, ptr]
    exact safe.width _
  have reload : readLE mem (regs 7 + 24) 8 = word (bytes[pos].toNat + 1) := by
    rw [ptr]
    exact (ready.live.2 bytes[pos]).2.1.trans (direct_width small)
  have address : regs 3 + regs 2 = regs 7 := by
    rw [scaled, tableBase, ptr, BitVec.add_comm]
    rfl
  have run := publishDirect regs flags mem fs' data pos bytes.length cap bytes[pos].toNat
    _ _ _ image (receiver.symm ▸ text) (receiver.symm ▸ link.1.flip) (receiver.symm ▸ ret)
    rbp ra stack' (receiver.symm ▸ flag) ready.disabled table reload address
    lt fits limit bound full cursor data' index wd space
  obtain ⟨before, after, steps, last, step, retPC, rsp, saved, goroutine, seg, l, h,
    ok, memory⟩ := run
  rw [receiver, ptr] at memory
  refine ⟨before, after, steps, last, step, retPC, rsp, saved, goroutine.trans g, seg,
    l.trans low, h.trans high, ok, memory, ?_⟩
  rw [memory]
  exact push_result ready safe flag (spill_ordinal spill.1 (advanced_ordinal r m))
    (by omega) bound (read_direct_at small full)

end BtcLean.Impl.ISA.X86.Next
