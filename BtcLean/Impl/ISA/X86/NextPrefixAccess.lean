import BtcLean.Impl.ISA.X86.NextFieldAccess

/-!
  # Checked x86-64 PUSHDATA tokens

  The record spill and the publication stores must preserve the
  saved frame pointer and return link through the last barrier test.

  Checked claims:
  * The width and capacity checks select the complete PUSHDATA tokens.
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

private theorem returnPayload (cur : Nat → Word) (f : Flags) (m : Memory) (fs ra sp bp : Word)
    (ex : UserSpan p.executable btcdAMD64NextBase btcdAMD64Next.size)
    (bpRead : UserSpan p.readable (sp - 8) 8) (link : UserSpan p.readable sp 8)
    (canonical : ra.toNat < 2 ^ 47)
    (mapped : Mapped btcdAMD64NextBase btcdAMD64Next m)
    (stack : cur 4 = frame sp)
    (saved : readLE m (sp - 8) 8 = bp) (caller : readLE m sp 8 = ra) :
    RunToRet (some p) ⟨btcdAMD64NextBase + 944, cur, f, m, fs⟩
      (fun t => t.pc = ra ∧ t.regs 4 = sp + 8 ∧ t.regs 5 = bp ∧ t.regs 14 = cur 14 ∧
        t.fsBase = fs ∧ t.regs 46 = cur 46 ∧ t.regs 47 = cur 47 ∧ t.regs 0 = 1 ∧ t.mem = m) := by
  have exec : Need (some p) (fun p => UserSpan p.executable btcdAMD64NextBase btcdAMD64Next.size) :=
    Need.some.mpr ex
  x86_block mapped
  simp only [stack, frame, ← BitVec.add_assoc, BitVec.sub_add_cancel]
  have target : (readLE m sp 8).toNat < 2 ^ 47 := by rwa [caller]
  exact ⟨bpRead, link, target, caller, trivial, saved⟩

private theorem publishPayload (r : Nat → Word) (f : Flags) (m : Memory) (fs ptr : Word)
    (pos k cap n : Nat) (ra sp bp : Word)
    (ex : UserSpan p.executable btcdAMD64NextBase btcdAMD64Next.size)
    (bpRead : UserSpan p.readable (sp - 8) 8) (link : UserSpan p.readable sp 8)
    (canonical : ra.toNat < 2 ^ 47)
    (mapped : Mapped btcdAMD64NextBase btcdAMD64Next m)
    (write : UserSpan p.writable (r 0) 88)
    (barrier : UserSpan p.readable btcdAMD64Barrier 4)
    (fetch : UserSpan p.readable (r 4 + 72) 8)
    (text : DisjointRead (r 0) 88 btcdAMD64NextBase btcdAMD64Next.size)
    (slot : DisjointRead (r 0) 88 (sp - 8) 8) (ret : DisjointRead (r 0) 88 sp 8)
    (saved : readLE m (sp - 8) 8 = bp) (caller : readLE m sp 8 = ra)
    (stack : r 4 = frame sp)
    (flag : DisjointRead (r 0) 88 btcdAMD64Barrier 4)
    (disabled : readLE m btcdAMD64Barrier 4 = 0)
    (spill : DisjointRead (r 0) 88 (r 4 + 72) 8)
    (reload : readLE m (r 4 + 72) 8 = ptr)
    (limit : cap < 2 ^ 63) (short : pos + 1 + k + n < 2 ^ 31) (full : pos + 1 + k + n ≤ cap)
    (cursor : r 13 = ((word pos).truncate 32).zeroExtend 64)
    (width : r 6 = word k) (field : r 15 = word n)
    (space : r 8 = word (cap - (pos + 1 + k))) :
    RunToRet (some p) ⟨btcdAMD64NextBase + 839, r, f, m, fs⟩
      (fun t => t.pc = ra ∧ t.regs 4 = sp + 8 ∧ t.regs 5 = bp ∧ t.regs 14 = r 14 ∧
        t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.regs 0 = 1 ∧
        t.mem = publishSlice m (r 0) ptr (r 1) (pos + 1 + k) n cap) := by
  have exec : Need (some p) (fun p => UserSpan p.executable btcdAMD64NextBase btcdAMD64Next.size) :=
    Need.some.mpr ex
  have add (a b : Nat) : word a + word b = word (a + b) := (BitVec.ofNat_add ..).symm
  x86_block mapped
  simp only [zeroAdd, cursor, field, width, narrow pos (by omega), add n k, addZero,
    narrow (n + k) (by omega), add (n + k) pos, narrow (n + k + pos) (by omega)]
  have next : word (n + k + pos) + 1 = word (pos + 1 + k + n) := by
    rw [show pos + 1 + k + n = n + k + pos + 1 by omega]
    exact BitVec.ofNat_add_ofNat _ _
  rw [next, narrow _ (by omega : pos + 1 + k + n < 2 ^ 32)]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have updated := mapped_store (off := 28) (n := 4) (v := word (pos + 1 + k + n))
    text (by decide) mapped
  x86_block updated
  have addr : btcdAMD64NextBase + (853#64 + (7#64 + 0x835d54)) = btcdAMD64Barrier := by decide
  have read : DisjointRead (r 0 + 28) 4 btcdAMD64Barrier 4 := flag.storeField 28 4 (by decide)
  rw [addr, read.read_store, disabled, ite_eq_right (by decide)]
  refine ⟨barrier, ?_⟩
  x86_block updated
  have readPtr : DisjointRead (r 0 + 28) 4 (r 4 + 72) 8 := spill.storeField 28 4 (by decide)
  simp only [zeroAdd, readPtr.read_store, reload]
  refine ⟨fetch, ?_⟩
  x86_block updated
  simp only [zeroAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have published : Mapped btcdAMD64NextBase btcdAMD64Next
      (setOpcode m (r 0) ptr (pos + 1 + k + n)) := mapped_store text (by decide) updated
  x86_block published
  have upper := payload_capacity full limit
  have pass : (decide ((word n).toNat < (word (cap - (pos + 1 + k))).toNat) ||
      word n == word (cap - (pos + 1 + k))) = true := by
    simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
    exact (Nat.lt_or_eq_of_le upper).imp_right BitVec.eq_of_toNat_eq
  rw [space, field, extend_small (by omega : n < 2 ^ 31), pass, ite_eq_right (by decide)]
  x86_block published
  simp only [zeroAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have sized := mapped_store (off := 56) (n := 8) (v := word n) text (by decide) published
  x86_block sized
  simp only [zeroAdd, space]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  let op := setOpcode m (r 0) ptr (pos + 1 + k + n)
  have lengths : Mapped btcdAMD64NextBase btcdAMD64Next
      (setLengths op (r 0) n (cap - (pos + 1 + k))) := mapped_store text (by decide) sized
  x86_block lengths
  have second : btcdAMD64NextBase + (914#64 + (7#64 + 0x835d17)) = btcdAMD64Barrier := by decide
  have off : readLE op btcdAMD64Barrier 4 = 0 := (read_opcode flag m _ _).trans disabled
  rw [second, read_lengths flag, off, ite_eq_left (by decide)]
  refine ⟨barrier, ?_⟩
  x86_block lengths
  simp only [zeroAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  apply returnPayload _ _ _ fs ra sp bp ex bpRead link canonical
  · exact mapped_store text (by decide) lengths
  · exact stack
  · exact (read_slice slot m ptr (r 1) (pos + 1 + k) n cap).trans saved
  · exact (read_slice ret m ptr (r 1) (pos + 1 + k) n cap).trans caller

/-- The PUSHDATA cases select the short-header path exactly when the
script has too few bytes to read the embedded length. -/
theorem checkedPrefixBounds {r : Nat → Word} {m : Memory} {fs data : Word} {pos size k : Nat}
    {op : UInt8} {s : State} (atWidth : AtWidth r m fs data pos size op s)
    (pref : Prefix op k)
    (lt : pos < size) (cap : Nat) (fits : size ≤ cap) (bound : cap < 2 ^ 63)
    (ex : UserSpan p.executable btcdAMD64NextBase btcdAMD64Next.size)
    (save : UserSpan p.writable (r 4 + 120) 8)
    (recordSave : UserSpan p.writable (r 4 + 72) 8)
    (read : UserSpan p.readable (r 0) 88)
    (capacity : readLE m (r 0 + 16) 8 = word cap)
    (mapped : Mapped btcdAMD64NextBase btcdAMD64Next m)
    (code : Apart (r 4 + 120) btcdAMD64NextBase btcdAMD64Next.size)
    (code' : Apart (r 4 + 72) btcdAMD64NextBase btcdAMD64Next.size)
    (obj : Apart (r 4 + 120) (r 0) 88) :
    CheckedArrives p s (AtPrefix r m fs data pos size cap k op) := by
  obtain ⟨pc, cur, flags, heap, fs'⟩ := s
  obtain ⟨whereAt, mem, seg, ptr, index, len, low, base, wd, sp, bp, tok, g, lo', hi',
    cmp, table, scale⟩ := atWidth
  change pc = _ at whereAt
  change heap = _ at mem
  change fs' = _ at seg
  change flags = _ at cmp
  have neg := pref.negative
  have ne : width op ≠ 1 := by
    rw [pref.width.1]
    intro eq
    rw [eq] at neg
    exact (by decide : ¬(1 : Word).toInt < 0) neg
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
  have order : (-word k).toInt ≤ (1 : Word).toInt := Int.le_trans (Int.le_of_lt neg) (by decide)
  simp only [zeroAdd, tok, field, capacity, pref.width.1, ite_eq_left (decide_eq_true order)]
  refine ⟨Spend.xSlot read (by decide), ?_⟩
  x86_block saved
  rw [wd, pref.width.1, ite_eq_right (fun e => Int.not_le.mpr neg (of_decide_eq_true e))]
  x86_block saved
  simp only [zeroAdd, ptr, sp]
  refine ⟨recordSave, ?_⟩
  have next : Mapped btcdAMD64NextBase btcdAMD64Next
      (store64 (store64 m (r 4 + 120) (r 0)) (r 4 + 72) (record btcdAMD64OpcodesBase op)) :=
    saved.afterStore 8 _ code'
  x86_block next
  simp only [zeroAdd, index, len, base, wd, pref.width.1, BitVec.neg_neg]
  rw [word_sub (by omega : pos ≤ cap), word_sub (by omega : pos ≤ size),
    remainder lt, remainder (by omega : pos < cap)]
  have step : BitVec.ofNat 64 pos + 1 = word (pos + 1) := BitVec.ofNat_add_ofNat pos 1
  have max := pref.width.2.2.2.2
  have addZero (w : Word) : w + 0 = w := BitVec.add_zero w
  simp only [step, guarded_offset _ (by omega : cap - (pos + 1) < 2 ^ 63), addZero]
  rw [word_signed (by omega : size - (pos + 1) < 2 ^ 63), word_signed (by omega : k < 2 ^ 63)]
  refine ⟨by dsimp only; split <;> decide, _, .refl, ?_, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, low, rfl,
    base,
    table, scale, sp, bp, tok, g, lo', hi'⟩
  simp only [decide_eq_true_eq, Int.ofNat_lt]
  by_cases full : k ≤ size - (pos + 1)
  · rw [ite_eq_left full, ite_eq_right (Nat.not_lt.mpr full)]
    rfl
  · rw [ite_eq_right full, ite_eq_left (Nat.lt_of_not_ge full)]
    rfl

/-- With sufficient stack and a disabled write barrier, Next returns true
on a complete PUSHDATA token, publishes the payload and skips its bytes. -/
theorem checked_prefixed (h : PushAccess p r m data bytes pos cap lt)
    (f : Flags) (fs : Word) {k : Nat}
    (pref : Prefix bytes[pos] k)
    (full : pos + 1 + k + payloadLen m data pos k ≤ bytes.length) :
    let op := bytes[pos]
    let n := payloadLen m data pos k
    let address := payloadBase data pos k cap
    let ptr := record btcdAMD64OpcodesBase op
    let saved := store64 (advanced r m) (frame (r 4) + 120) (r 0)
    let heap := store64 saved (frame (r 4) + 72) ptr
    Returns p ⟨btcdAMD64NextBase, r, f, m, fs⟩ (fun t =>
      t.pc = readLE m (r 4) 8 ∧ t.regs 4 = r 4 + 8 ∧ t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧
      t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.regs 0 = 1 ∧
      t.mem = publishSlice heap (r 0) ptr address (pos + 1 + k) n cap ∧
      SliceResult m t.mem (r 0) data btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase
        btcdAMD64Barrier bytes pos cap (pos + 1 + k) n op address) := by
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
  obtain ⟨_, head, path, branch⟩ := checkedPrefixBounds width pref lt cap fits limit
    h.entry.text (by rw [sp]; exact h.save)
    (by rw [sp]; exact h.recordRW.1)
    (by rw [tok]; exact h.entry.read) (by rw [tok]; exact now.capacity)
    first (by rw [sp]; exact h.extra) (by rw [sp]; exact h.recordCode)
    (by rw [sp, tok]; exact h.spill.1)
  apply Returns.prepend path
  let ptr := record btcdAMD64OpcodesBase bytes[pos]
  let firstSpill := store64 (advanced r m) (frame (r 4) + 120) (r 0)
  let mem := store64 firstSpill (frame (r 4) + 72) ptr
  have ready := (now.spill h.spill (r 0)).spill h.recordSlot ptr
  have image : Mapped btcdAMD64NextBase btcdAMD64Next mem :=
    (first.afterStore 8 _ h.extra).afterStore 8 _ h.recordCode
  have slot : frame (r 4) + 72 = r 4 + (-40) := by
    simp only [frame, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have rbp : readLE mem (r 4 - 8) 8 = r 5 := by
    have gap : Apart (r 4 + (-40)) (r 4 + (-8)) 8 := DisjointRead.atOffsets _ (by decide)
    rw [BitVec.add_neg_eq_sub (y := 8)] at gap
    unfold mem
    rw [slot]
    exact (gap.read_store _ _).trans h.saved.1
  have ra : readLE mem (r 4) 8 = readLE m (r 4) 8 := by
    have gap : Apart (r 4 + (-40)) (r 4 + 0#64) 8 := DisjointRead.atOffsets _ (by decide)
    rw [BitVec.add_zero] at gap
    unfold mem
    rw [slot]
    exact (gap.read_store _ _).trans h.saved.2
  have complete : k ≤ bytes.length - (pos + 1) := by omega
  have code' : Mapped btcdAMD64NextBase btcdAMD64Next head.mem := by
    rw [branch.2.1, sp, tok]
    exact image
  obtain ⟨_, ⟨pc, mid, f', heap, fs'⟩, loads, loaded⟩ :=
    checked_length branch pref lt fits limit complete h.entry.text h.lookup.2.2.1 code'
  apply Returns.prepend loads
  unfold AtLength at loaded
  simp only [sp, bp, tok, thread, loV, hiV] at loaded
  obtain ⟨rfl, rfl, seg, base, wd, room, remain, index, field, _, _, stack', _, receiver,
    g, low, high⟩ := loaded
  rw [payloadLen_eq h.input.view ready.view complete] at field
  obtain ⟨_, ⟨q, regs, flags, out, z⟩, checks, checked⟩ :=
    checked_payload mid f' mem fs' field remain (by omega) (by omega) h.entry.text image
  apply Returns.prepend checks
  simp only [ite_eq_left (show payloadLen m data pos k ≤ bytes.length - (pos + 1 + k) by omega)]
    at checked
  obtain ⟨rfl, rfl, rfl, rfl⟩ := checked
  have run := publishPayload regs flags mem z ptr pos k cap (payloadLen m data pos k)
    _ _ _ h.entry.text h.entry.saved h.entry.link h.canonical
    image (by rw [receiver]; exact h.write) h.barrier
    (by rw [stack']; exact h.recordRW.2) (receiver.symm ▸ h.text)
    (receiver.symm ▸ h.link.1.flip) (receiver.symm ▸ h.ret)
    rbp ra stack' (receiver.symm ▸ h.flag) ready.disabled
    (by rw [receiver, stack']; exact h.recordSlot.1.flip) (by rw [stack']; exact readLE_store64 ..)
    limit (by omega) (by omega) index wd field room
  obtain ⟨before, after, steps, last, step, retPC, rsp, saved, goroutine, segment, l, hi,
    ok, memory⟩ := run
  rw [receiver, base] at memory
  refine ⟨before, after, steps, last, step, retPC, rsp, saved, goroutine.trans g, segment.trans seg,
    l.trans low, hi.trans high, ok, memory, ?_⟩
  rw [memory]
  have keep : Apart (frame (r 4) + 72) (r 0 + 32) 4 := h.recordSlot.1.field 32 4 (by decide)
  have ord := congrArg (BitVec.truncate 32) (keep.read_store firstSpill ptr)
  exact slice_result ready h.safe h.flag
    (ord.trans (spill_ordinal h.spill.1 (advanced_ordinal r m)))
    full bound (fun _ => payloadBase_eq (by omega)) (read_payload h.input.view pref full)

end BtcLean.Impl.ISA.X86.Next
