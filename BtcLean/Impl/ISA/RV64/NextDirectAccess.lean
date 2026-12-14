import BtcLean.Impl.ISA.RV64.NextPushAccess

/-!
  # Permission checks for successful RV64 direct pushes

  After the bounds check the linked Go code reloads the selected
  record, checks the payload slice and reads the runtime flag again.

  Checked claims:
  * With the barrier disabled, a complete OP_DATA_1 through OP_DATA_75
    returns true, advances the cursor and publishes the Lean payload.
    The checked trace starts at Next and returns to the saved caller PC.
-/

namespace BtcLean.Impl.ISA.RV64.Next

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 16384

variable {p : Permissions} {r : Nat → Word} {m : Memory} {data : Word} {bytes : List UInt8}
  {pos cap : Nat} {lt : pos < bytes.length}

private theorem returnPush (cur : Nat → Word) (m : Memory) (ra sp g : Word)
    (ex : TextAccess p btcdRV64NextBase btcdRV64Next.size)
    (reloadPC : DataAccess p.readable (frame sp) 8)
    (mapped : Text.Mapped btcdRV64NextBase btcdRV64Next m)
    (stack : cur 2 = frame sp) (thread : cur 27 = g)
    (saved : readLE m (frame sp) 8 = ra) (aligned : ra &&& ~~~1 = ra) :
    RunToRet (some p) ⟨btcdRV64NextBase + 338, cur, m⟩ (fun t => t.pc = ra ∧ t.regs 1 = ra ∧
      t.regs 2 = sp ∧ t.regs 27 = g ∧ t.regs 10 = 1 ∧ t.mem = m) := by
  have restored : frame sp + 104 = sp := by
    unfold frame
    rw [BitVec.add_assoc]
    exact BitVec.add_zero sp
  have exec : Need (some p) (fun p => TextAccess p btcdRV64NextBase btcdRV64Next.size) :=
    Need.some.mpr ex
  rv_block mapped
  rw [stack, saved, restored, aligned]
  exact ⟨reloadPC, rfl, rfl, rfl, thread, trivial⟩

private theorem publishDirect (r : Nat → Word) (m : Memory) (data : Word)
    (pos size cap n : Nat) (ra sp : Word)
    (ex : TextAccess p btcdRV64NextBase btcdRV64Next.size)
    (reloadPC : DataAccess p.readable (frame sp) 8)
    (mapped : Text.Mapped btcdRV64NextBase btcdRV64Next m)
    (write : Span p.writable (r 10) 88) (addrAligned : (r 10).toNat % 8 = 0)
    (barrier : DataAccess p.readable btcdRV64Barrier 4)
    (widthRead : DataAccess p.readable (r 5 + 24) 8)
    (text : DisjointRead (r 10) 88 btcdRV64NextBase btcdRV64Next.size)
    (slot : DisjointRead (r 10) 88 (frame sp) 8) (saved : readLE m (frame sp) 8 = ra)
    (stack : r 2 = frame sp) (aligned : ra &&& ~~~1 = ra)
    (flag : DisjointRead (r 10) 88 btcdRV64Barrier 4)
    (disabled : readLE m btcdRV64Barrier 4 = 0)
    (table : DisjointRead (r 10) 88 (r 5 + 24) 8)
    (reload : readLE m (r 5 + 24) 8 = word (n + 1))
    (lt : pos < size) (fits : size ≤ cap) (bound : cap < 2 ^ 63)
    (full : n ≤ size - (pos + 1))
    (cursor : r 6 = word pos) (base : r 18 = data + word pos)
    (width : r 19 = word (n + 1)) (space : r 20 = word (cap - pos)) :
    RunToRet (some p) ⟨btcdRV64NextBase + 236, r, m⟩ (fun t => t.pc = ra ∧ t.regs 1 = ra ∧
      t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 10 = 1 ∧
      t.mem = pushMemory m (r 10) (r 5) data (pos + 1) n cap) := by
  have addr : btcdRV64NextBase + (242#64 + (0x7c3000 + 0x1e6)) = btcdRV64Barrier := by decide
  have read : DisjointRead (r 10 + 28) 4 btcdRV64Barrier 4 := flag.storeField 28 4 (by decide)
  have add : word pos + word (n + 1) = word (pos + 1 + n) := by
    rw [word, word, word, ← BitVec.ofNat_add]
    congr 1
    omega
  have exec : Need (some p) (fun p => TextAccess p btcdRV64NextBase btcdRV64Next.size) :=
    Need.some.mpr ex
  rv_block mapped
  rw [cursor, width, add]
  refine ⟨Spend.rvSlot write addrAligned (by decide) (by decide) (by decide), ?_⟩
  have updated := mapped_store (off := 28) (n := 4) (v := word (pos + 1 + n))
    text (by decide) mapped
  rv_block updated
  rw [addr, read.read_store, disabled, ite_eq_left (by decide)]
  refine ⟨barrier, ?_⟩
  rv_block updated
  refine ⟨Spend.rvSlot write addrAligned (by decide) (by decide) (by decide), ?_⟩
  have published : Text.Mapped btcdRV64NextBase btcdRV64Next
      (setOpcode m (r 10) (r 5) (pos + 1 + n)) := mapped_store text (by decide) updated
  rv_block published
  refine ⟨widthRead, ?_⟩
  obtain ⟨upper, lower⟩ := slice_bounds lt fits bound full
  rw [read_opcode table, reload, space, ite_eq_right
    (fun h => Nat.not_lt.mpr upper (of_decide_eq_true h))]
  rv_block published
  change (1 : Word).toNat ≤ (word (n + 1)).toNat at lower
  rw [ite_eq_right (fun h => Nat.not_lt.mpr lower (of_decide_eq_true h))]
  rv_block published
  rw [word_pred]
  refine ⟨Spend.rvSlot write addrAligned (by decide) (by decide) (by decide), ?_⟩
  have sized := mapped_store (off := 56) (n := 8) (v := word n) text (by decide) published
  rv_block sized
  rw [space]
  have rem : word (cap - pos) + (-1) = word (cap - (pos + 1)) := by
    rw [BitVec.add_neg_eq_sub, ← Nat.sub_sub]
    exact word_sub (by omega : 1 ≤ cap - pos)
  rw [rem]
  refine ⟨Spend.rvSlot write addrAligned (by decide) (by decide) (by decide), ?_⟩
  let op := setOpcode m (r 10) (r 5) (pos + 1 + n)
  have lengths : Text.Mapped btcdRV64NextBase btcdRV64Next
      (setLengths op (r 10) n (cap - (pos + 1))) := mapped_store text (by decide) sized
  rv_block lengths
  have second : btcdRV64NextBase + (302#64 + (0x7c3000 + 0x1aa)) = btcdRV64Barrier := by decide
  have off : readLE op btcdRV64Barrier 4 = 0 := (read_opcode flag m _ _).trans disabled
  rw [second, read_lengths flag, off, ite_eq_left (by decide)]
  refine ⟨barrier, ?_⟩
  rv_block lengths
  have payload : data + word pos + 1 = data + word (pos + 1) := by
    rw [BitVec.add_assoc, word, word, BitVec.ofNat_add]
    rfl
  rw [base, payload]
  refine ⟨Spend.rvSlot write addrAligned (by decide) (by decide) (by decide), ?_⟩
  apply returnPush _ _ ra sp (r 27) ex reloadPC
  · exact mapped_store text (by decide) lengths
  · exact stack
  · rfl
  · exact (read_push slot m (r 5) data (pos + 1) n cap).trans saved
  · exact aligned

/-- A direct push reaches the cursor store exactly when its payload
fits. A truncated push takes the linked error path. -/
theorem checked_direct_bounds (h : PushAccess p r m data bytes pos cap lt)
    (lo : 1 ≤ bytes[pos].toNat) (small : bytes[pos].toNat ≤ 75) :
    CheckedArrives p ⟨btcdRV64NextBase, r, m⟩ (fun t =>
      t.pc = (if bytes[pos].toNat ≤ bytes.length - (pos + 1) then
        btcdRV64NextBase + 236 else btcdRV64NextBase + 350) ∧ t.mem = spilled r m ∧
      t.regs 5 = record btcdRV64OpcodesBase bytes[pos] ∧ t.regs 6 = word pos ∧
      t.regs 18 = data + word pos ∧ t.regs 19 = word (bytes[pos].toNat + 1) ∧
      t.regs 20 = word (cap - pos) ∧ t.regs 2 = frame (r 2) ∧
      t.regs 10 = r 10 ∧ t.regs 27 = r 27) := by
  have posWidth := direct_positive lo small
  have ne : OpcodeTable.width bytes[pos] ≠ 1 := by
    intro one
    rw [one] at posWidth
    exact (by decide : ¬1 < (1 : Word).toInt) posWidth
  obtain ⟨⟨pc, cur, heap⟩, path, dest, mem, ptr, index, len, idx, base, width, space,
    sp, tok, g⟩ := h.branch ne
  dsimp only at dest mem ptr index len idx base width space sp tok g
  change (1 : Word).toInt < (OpcodeTable.width bytes[pos]).toInt at posWidth
  rw [ite_eq_right (Int.not_le.mpr posWidth)] at dest
  subst pc heap
  have ex := h.entry.text
  have image : Text.Mapped btcdRV64NextBase btcdRV64Next (spilled r m) :=
    CheckedTrace.mapped path h.mapped ex.2
  have fits := h.fits
  have limit := h.limit
  apply arrivesAfter path
  rv_block image
  rw [idx, len, base, width, direct_width small, space, slice_mask (by omega : pos < cap) limit,
    word_sub (by omega : pos ≤ cap), word_sub (by omega : pos ≤ bytes.length)]
  rw [word_signed (by omega : bytes.length - pos < 2 ^ 63),
    word_signed (by omega : bytes[pos].toNat + 1 < 2 ^ 63)]
  simp only [decide_eq_true_eq, Int.ofNat_lt]
  refine ⟨_, .refl, ?_, rfl, ptr, index, rfl, width.trans (direct_width small), rfl, sp, tok, g⟩
  by_cases full : bytes[pos].toNat ≤ bytes.length - (pos + 1)
  · rw [ite_eq_left full, ite_eq_right (by omega : ¬bytes.length - pos < bytes[pos].toNat + 1)]
    rfl
  · rw [ite_eq_right full, ite_eq_left (by omega : bytes.length - pos < bytes[pos].toNat + 1)]
    rfl

/-- Each complete direct push returns true with the slice selected by
Token.read. The trace checks both reads of the width, both flag tests,
the link and receiver spills and all receiver stores. -/
theorem checked_direct (h : PushAccess p r m data bytes pos cap lt)
    (lo : 1 ≤ bytes[pos].toNat) (small : bytes[pos].toNat ≤ 75)
    (full : bytes[pos].toNat ≤ bytes.length - (pos + 1)) :
    let op := bytes[pos]
    Returns p ⟨btcdRV64NextBase, r, m⟩ (fun t =>
      t.pc = r 1 ∧ t.regs 1 = r 1 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.regs 10 = 1 ∧
      t.mem = pushMemory (spilled r m) (r 10) (record btcdRV64OpcodesBase op) data
        (pos + 1) op.toNat cap ∧
      PushResult m t.mem (r 10) data btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase
        btcdRV64Barrier bytes pos cap (pos + 1) op.toNat op) := by
  dsimp only
  obtain ⟨⟨pc, cur, heap⟩, path, dest, mem, ptr, index, base, width, space,
    sp, tok, g⟩ := checked_direct_bounds h lo small
  dsimp only at dest mem ptr index base width space sp tok g
  rw [ite_eq_left full] at dest
  subst pc heap
  have ex := h.entry.text
  have image : Text.Mapped btcdRV64NextBase btcdRV64Next (spilled r m) :=
    CheckedTrace.mapped path h.mapped ex.2
  have ready := h.after
  have reload := (ready.live.2 bytes[pos]).2.1.trans (direct_width small)
  have run := publishDirect cur (spilled r m) data pos bytes.length cap bytes[pos].toNat
    (r 1) (r 2) ex h.entry.link image (tok.symm ▸ h.write) (by rw [tok]; exact h.entry.aligned)
    h.barrier (ptr.symm ▸ h.lookup.2.2.2) (tok.symm ▸ h.text) (tok.symm ▸ h.link.1.flip)
    h.saved sp h.aligned (tok.symm ▸ h.flag) ready.disabled (by rw [tok, ptr]; exact h.safe.width _)
    (ptr.symm ▸ reload) lt h.fits h.limit full index base width space
  obtain ⟨before, after, steps, last, step, retPC, saved, rsp, goroutine, ok, memory⟩ := run
  rw [tok, ptr] at memory
  refine ⟨before, after, path.trans steps, last, step, retPC, saved, rsp, goroutine.trans g, ok,
    memory, ?_⟩
  rw [memory]
  exact push_result ready h.safe h.flag (spill_ordinal h.spill.1 (advanced_ordinal r m))
    (by omega) h.bound (read_direct_at small full)

end BtcLean.Impl.ISA.RV64.Next
