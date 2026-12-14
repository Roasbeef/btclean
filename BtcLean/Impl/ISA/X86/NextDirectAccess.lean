import BtcLean.Impl.ISA.X86.NextPushAccess

/-!
  # Checked x86-64 direct pushes

  The receiver spill and the publication stores must preserve the
  saved frame pointer and return link through the last barrier test.

  Checked claims:
  * The width and capacity checks select the complete direct pushes.
  * Each such push returns true with the published slice and cursor.
-/

namespace BtcLean.Impl.ISA.X86.Next

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE store64 Apart DisjointRead
  readLE_store64 read_after_spill)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64 (Permissions)

set_option maxRecDepth 16384

open BtcLean.Impl.Btcd.RiscV.OpcodeTable (width)

variable {p : Permissions} {r : Nat → Word} {m : Memory} {data : Word}
  {bytes : List UInt8} {pos cap : Nat} {lt : pos < bytes.length}

private theorem zeroAdd (w : Word) : 0 + w = w := BitVec.zero_add w
private theorem addZero (w : Word) : w + 0 = w := BitVec.add_zero w

private theorem narrow (n : Nat) (h : n < 2 ^ 32) :
    ((word n).truncate 32).zeroExtend 64 = word n := by
  apply BitVec.eq_of_toNat_eq
  simp [word, BitVec.truncate, BitVec.zeroExtend]
  omega

private theorem returnPush (cur : Nat → Word) (f : Flags) (m : Memory) (fs ra sp bp : Word)
    (ex : UserSpan p.executable btcdAMD64NextBase btcdAMD64Next.size)
    (bpRead : UserSpan p.readable (sp - 8) 8) (link : UserSpan p.readable sp 8)
    (canonical : ra.toNat < 2 ^ 47)
    (mapped : Mapped btcdAMD64NextBase btcdAMD64Next m)
    (stack : cur 4 = frame sp)
    (saved : readLE m (sp - 8) 8 = bp) (caller : readLE m sp 8 = ra) :
    RunToRet (some p) ⟨btcdAMD64NextBase + 327, cur, f, m, fs⟩
      (fun t => t.pc = ra ∧ t.regs 4 = sp + 8 ∧ t.regs 5 = bp ∧ t.regs 14 = cur 14 ∧
        t.fsBase = fs ∧ t.regs 46 = cur 46 ∧ t.regs 47 = cur 47 ∧ t.regs 0 = 1 ∧ t.mem = m) := by
  have exec : Need (some p) (fun p => UserSpan p.executable btcdAMD64NextBase btcdAMD64Next.size) :=
    Need.some.mpr ex
  x86_block mapped
  simp only [stack, frame, ← BitVec.add_assoc, BitVec.sub_add_cancel]
  have target : (readLE m sp 8).toNat < 2 ^ 47 := by rwa [caller]
  exact ⟨bpRead, link, target, caller, trivial, saved⟩

private theorem publishDirect (r : Nat → Word) (f : Flags) (m : Memory) (fs data : Word)
    (pos size cap n : Nat) (ra sp bp : Word)
    (ex : UserSpan p.executable btcdAMD64NextBase btcdAMD64Next.size)
    (bpRead : UserSpan p.readable (sp - 8) 8) (link : UserSpan p.readable sp 8)
    (canonical : ra.toNat < 2 ^ 47)
    (mapped : Mapped btcdAMD64NextBase btcdAMD64Next m)
    (write : UserSpan p.writable (r 0) 88)
    (barrier : UserSpan p.readable btcdAMD64Barrier 4)
    (fetch : UserSpan p.readable (r 7 + 24) 8)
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
    RunToRet (some p) ⟨btcdAMD64NextBase + 211, r, f, m, fs⟩
      (fun t => t.pc = ra ∧ t.regs 4 = sp + 8 ∧ t.regs 5 = bp ∧ t.regs 14 = r 14 ∧
        t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.regs 0 = 1 ∧
        t.mem = pushMemory m (r 0) (r 7) data (pos + 1) n cap) := by
  have exec : Need (some p) (fun p => UserSpan p.executable btcdAMD64NextBase btcdAMD64Next.size) :=
    Need.some.mpr ex
  have add : word (n + 1) + word pos = word (pos + 1 + n) := by
    rw [word, word, word, ← BitVec.ofNat_add]
    congr 1
    omega
  x86_block mapped
  simp only [zeroAdd, cursor, len, narrow pos (by omega), add, narrow (pos + 1 + n) (by omega)]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have updated := mapped_store (off := 28) (n := 4) (v := word (pos + 1 + n))
    text (by decide) mapped
  x86_block updated
  have addr : btcdAMD64NextBase + (217#64 + (7#64 + 0x835fd0)) = btcdAMD64Barrier := by decide
  have read : DisjointRead (r 0 + 28) 4 btcdAMD64Barrier 4 := flag.storeField 28 4 (by decide)
  rw [addr, read.read_store, disabled, ite_eq_left (by decide)]
  refine ⟨barrier, ?_⟩
  x86_block updated
  simp only [zeroAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have published : Mapped btcdAMD64NextBase btcdAMD64Next
      (setOpcode m (r 0) (r 7) (pos + 1 + n)) := mapped_store text (by decide) updated
  x86_block published
  obtain ⟨upper, lower⟩ := slice_bounds lt fits bound full
  have address : r 3 + (r 2 + 24) = r 7 + 24 := by rw [← BitVec.add_assoc, ptr]
  simp only [zeroAdd, address, read_opcode table, reload, space]
  refine ⟨fetch, ?_⟩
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
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have sized := mapped_store (off := 56) (n := 8) (v := word n) text (by decide) published
  x86_block sized
  have rem : word (cap - pos) + (-1) = word (cap - (pos + 1)) := by
    rw [BitVec.add_neg_eq_sub, ← Nat.sub_sub]
    exact word_sub (by omega : 1 ≤ cap - pos)
  simp only [zeroAdd, space, rem]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  let op := setOpcode m (r 0) (r 7) (pos + 1 + n)
  have lengths : Mapped btcdAMD64NextBase btcdAMD64Next
      (setLengths op (r 0) n (cap - (pos + 1))) := mapped_store text (by decide) sized
  x86_block lengths
  have second : btcdAMD64NextBase + (290#64 + (4#64 + (4#64 + (7#64 + 0x835f7f)))) =
      btcdAMD64Barrier := by decide
  have off : readLE op btcdAMD64Barrier 4 = 0 := (read_opcode flag m _ _).trans disabled
  rw [second, read_lengths flag, off, ite_eq_left (by decide)]
  refine ⟨barrier, ?_⟩
  x86_block lengths
  simp only [zeroAdd, addZero, base, index]
  rw [show word pos + 1 = word (pos + 1) from BitVec.ofNat_add_ofNat pos 1]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  apply returnPush _ _ _ fs ra sp bp ex bpRead link canonical
  · exact mapped_store text (by decide) lengths
  · exact stack
  · exact (read_push slot m (r 7) data (pos + 1) n cap).trans saved
  · exact (read_push ret m (r 7) data (pos + 1) n cap).trans caller

/-- The original width comparison bypasses the length-prefixed cases.
The remaining signed check admits exactly the complete direct pushes. -/
theorem checkedDirectBounds {r : Nat → Word} {m : Memory} {fs data : Word} {pos size : Nat}
    {op : UInt8} {s : State} (atWidth : AtWidth r m fs data pos size op s)
    (lo : 1 ≤ op.toNat) (small : op.toNat ≤ 75)
    (lt : pos < size) (cap : Nat) (fits : size ≤ cap) (bound : cap < 2 ^ 63)
    (ex : UserSpan p.executable btcdAMD64NextBase btcdAMD64Next.size)
    (save : UserSpan p.writable (r 4 + 120) 8)
    (read : UserSpan p.readable (r 0) 88)
    (capacity : readLE m (r 0 + 16) 8 = word cap)
    (mapped : Mapped btcdAMD64NextBase btcdAMD64Next m)
    (code : Apart (r 4 + 120) btcdAMD64NextBase btcdAMD64Next.size)
    (obj : Apart (r 4 + 120) (r 0) 88) :
    CheckedArrives p s (AtDirect r m fs data pos size cap op) := by
  obtain ⟨pc, cur, flags, heap, fs'⟩ := s
  obtain ⟨whereAt, mem, seg, ptr, index, len, low, base, wd, sp, bp, tok, g, lo', hi',
    cmp, table, scale⟩ := atWidth
  change pc = _ at whereAt
  change heap = _ at mem
  change fs' = _ at seg
  change flags = _ at cmp
  have posWidth := direct_positive lo small
  have ne : width op ≠ 1 := by
    intro one
    rw [one] at posWidth
    exact (by decide : ¬1 < (1 : Word).toInt) posWidth
  rw [ite_eq_right ne] at whereAt
  subst pc heap fs' flags
  dsimp only at ptr index len low base wd sp bp tok g lo' hi' table scale
  have saved : Mapped btcdAMD64NextBase btcdAMD64Next (store64 m (r 4 + 120) (r 0)) :=
    mapped.afterStore 8 (r 0) code
  have field := read_after_spill m _ (r 0 + 16) (r 0) 8 (obj.field 16 8 (by decide))
  x86_block mapped
  simp only [zeroAdd, sp, tok]
  refine ⟨save, ?_⟩
  x86_block saved
  change (1 : Word).toInt < (width op).toInt at posWidth
  simp only [zeroAdd, tok, field, capacity, ite_eq_right
    (fun h => Int.not_le.mpr posWidth (of_decide_eq_true h))]
  refine ⟨Spend.xSlot read (by decide), ?_⟩
  x86_block saved
  rw [index, len, wd, direct_width small]
  have mask : (-(word cap - word pos)).sshiftRight 63 &&& word pos = word pos := by
    rw [BitVec.and_comm, BitVec.neg_sub, BitVec.add_comm, ← BitVec.sub_eq_add_neg]
    exact slice_mask (by omega) bound
  rw [mask, word_sub (by omega : pos ≤ cap), word_sub (by omega : pos ≤ size)]
  rw [word_signed (by omega : size - pos < 2 ^ 63),
    word_signed (by omega : op.toNat + 1 < 2 ^ 63)]
  refine ⟨by dsimp only; split <;> decide, _, .refl, ?_, rfl, rfl,
    ptr, rfl, rfl, rfl, low, base,
    wd.trans (direct_width small),
    table, scale, sp, bp, tok, g, lo', hi'⟩
  simp only [decide_eq_true_eq, Int.ofNat_lt]
  by_cases full : op.toNat ≤ size - (pos + 1)
  · rw [ite_eq_left full, ite_eq_right (by omega : ¬size - pos < op.toNat + 1)]
    rfl
  · rw [ite_eq_right full, ite_eq_left (by omega : size - pos < op.toNat + 1)]
    rfl

/-- For any complete direct push at a live cursor, with sufficient stack
and a disabled write barrier, Next returns true. The new data slice
points to the payload read by Token.read and the cursor skips it. -/
theorem checked_direct (h : PushAccess p r m data bytes pos cap lt)
    (f : Flags) (fs : Word)
    (lo : 1 ≤ bytes[pos].toNat) (small : bytes[pos].toNat ≤ 75)
    (full : bytes[pos].toNat ≤ bytes.length - (pos + 1)) :
    let op := bytes[pos]
    let heap := store64 (advanced r m) (frame (r 4) + 120) (r 0)
    Returns p ⟨btcdAMD64NextBase, r, f, m, fs⟩ (fun t =>
      t.pc = readLE m (r 4) 8 ∧ t.regs 4 = r 4 + 8 ∧ t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧
      t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.regs 0 = 1 ∧
      t.mem = pushMemory heap (r 0) (record btcdAMD64OpcodesBase op) data (pos + 1) op.toNat cap ∧
      PushResult m t.mem (r 0) data btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase
        btcdAMD64Barrier bytes pos cap (pos + 1) op.toNat op) := by
  dsimp only
  have bound := h.bound
  have fits := h.fits
  have limit := h.limit
  apply h.branch f fs
  intro cur t sp bp tok thread loV hiV width
  have first : Mapped btcdAMD64NextBase btcdAMD64Next (advanced r m) :=
    mapped_store h.text (by decide) (h.mapped.afterStore 8 (r 5) h.code)
  have now : Input (advanced r m) (r 0) data btcdAMD64Slot btcdAMD64OpcodesBase
      btcdAMD64SuccessBase btcdAMD64Barrier bytes pos cap :=
    h.input.advanced h.link h.safe h.flag _ _
  obtain ⟨_, ⟨pc, regs, flags, heap, fs'⟩, path, branch⟩ :=
    checkedDirectBounds width lo small lt cap fits limit
    h.entry.text (by rw [sp]; exact h.save)
    (by rw [tok]; exact h.entry.read) (by rw [tok]; exact now.capacity)
    first (by rw [sp]; exact h.extra)
    (by rw [sp, tok]; exact h.spill.1)
  apply Returns.prepend path
  unfold AtDirect at branch
  simp only [sp, bp, tok, thread, loV, hiV, ite_eq_left full] at branch
  obtain ⟨rfl, rfl, rfl, ptr, index, space, _, cursor, data', wd, tableBase, scaled, stack',
    _, receiver, g, low, high⟩ := branch
  let mem := store64 (advanced r m) (frame (r 4) + 120) (r 0)
  have ready := now.spill h.spill (r 0)
  have image : Mapped btcdAMD64NextBase btcdAMD64Next mem := first.afterStore 8 _ h.extra
  obtain ⟨rbp, ra⟩ := h.saved
  have table : DisjointRead (regs 0) 88 (regs 7 + 24) 8 := by
    rw [receiver, ptr]
    exact h.safe.width _
  have reload : readLE mem (regs 7 + 24) 8 = word (bytes[pos].toNat + 1) := by
    rw [ptr]
    exact (ready.live.2 bytes[pos]).2.1.trans (direct_width small)
  have address : regs 3 + regs 2 = regs 7 := by
    rw [scaled, tableBase, ptr, BitVec.add_comm]
    rfl
  have run := publishDirect regs flags mem fs' data pos bytes.length cap bytes[pos].toNat
    _ _ _ h.entry.text h.entry.saved h.entry.link h.canonical
    image (by rw [receiver]; exact h.write) h.barrier
    (by rw [ptr]; exact h.lookup.2.2.2) (receiver.symm ▸ h.text)
    (receiver.symm ▸ h.link.1.flip) (receiver.symm ▸ h.ret)
    rbp ra stack' (receiver.symm ▸ h.flag) ready.disabled table reload address
    lt fits limit bound full cursor data' index wd space
  obtain ⟨before, after, steps, last, step, retPC, rsp, saved, goroutine, seg, l, hi,
    ok, memory⟩ := run
  rw [receiver, ptr] at memory
  refine ⟨before, after, steps, last, step, retPC, rsp, saved, goroutine.trans g, seg,
    l.trans low, hi.trans high, ok, memory, ?_⟩
  rw [memory]
  exact push_result ready h.safe h.flag (spill_ordinal h.spill.1 (advanced_ordinal r m))
    (by omega) bound (read_direct_at small full)

end BtcLean.Impl.ISA.X86.Next
