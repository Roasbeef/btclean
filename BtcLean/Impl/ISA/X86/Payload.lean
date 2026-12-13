import BtcLean.Impl.ISA.X86.Field

/-!
  # Complete PUSHDATA tokens on x86-64

  The successful branch checks the computed slice against the capacity
  before publishing the length, capacity and backing pointer.

  Checked claims:
  * With sufficient stack and a disabled barrier, Next returns true on
    every complete length-prefixed push. The payload, cursor and suffix
    agree with the independent parser, including for an empty push.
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

private theorem returnPayload (cur : Nat → Word) (f : Flags) (m : Memory) (fs ra sp bp : Word)
    (mapped : Mapped btcdAMD64NextBase btcdAMD64Next m)
    (stack : cur 4 = frame sp)
    (saved : readLE m (sp - 8) 8 = bp) (caller : readLE m sp 8 = ra) :
    Finishes ⟨btcdAMD64NextBase + 944, cur, f, m, fs⟩
      (fun t => t.pc = ra ∧ t.regs 4 = sp + 8 ∧ t.regs 5 = bp ∧ t.regs 14 = cur 14 ∧
        t.fsBase = fs ∧ t.regs 46 = cur 46 ∧ t.regs 47 = cur 47 ∧ t.regs 0 = 1 ∧ t.mem = m) := by
  x86_block mapped
  simp only [stack, frame, ← BitVec.add_assoc, BitVec.sub_add_cancel]
  exact ⟨caller, trivial, saved⟩

private theorem publishPayload (r : Nat → Word) (f : Flags) (m : Memory) (fs ptr : Word)
    (pos k cap n : Nat) (ra sp bp : Word)
    (mapped : Mapped btcdAMD64NextBase btcdAMD64Next m)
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
    Finishes ⟨btcdAMD64NextBase + 839, r, f, m, fs⟩
      (fun t => t.pc = ra ∧ t.regs 4 = sp + 8 ∧ t.regs 5 = bp ∧ t.regs 14 = r 14 ∧
        t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.regs 0 = 1 ∧
        t.mem = publishSlice m (r 0) ptr (r 1) (pos + 1 + k) n cap) := by
  have add (a b : Nat) : word a + word b = word (a + b) := (BitVec.ofNat_add ..).symm
  x86_block mapped
  simp only [zeroAdd, cursor, field, width, narrow pos (by omega), add n k, addZero,
    narrow (n + k) (by omega), add (n + k) pos, narrow (n + k + pos) (by omega)]
  have next : word (n + k + pos) + 1 = word (pos + 1 + k + n) := by
    rw [show pos + 1 + k + n = n + k + pos + 1 by omega]
    exact BitVec.ofNat_add_ofNat _ _
  rw [next, narrow _ (by omega : pos + 1 + k + n < 2 ^ 32)]
  have updated := mapped_store (off := 28) (n := 4) (v := word (pos + 1 + k + n))
    text (by decide) mapped
  x86_block updated
  have addr : btcdAMD64NextBase + (853#64 + (7#64 + 0x835d54)) = btcdAMD64Barrier := by decide
  have read : DisjointRead (r 0 + 28) 4 btcdAMD64Barrier 4 := flag.storeField 28 4 (by decide)
  rw [addr, read.read_store, disabled, ite_eq_right (by decide)]
  x86_block updated
  have readPtr : DisjointRead (r 0 + 28) 4 (r 4 + 72) 8 := spill.storeField 28 4 (by decide)
  simp only [zeroAdd, readPtr.read_store, reload]
  x86_block updated
  simp only [zeroAdd]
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
  have sized := mapped_store (off := 56) (n := 8) (v := word n) text (by decide) published
  x86_block sized
  simp only [zeroAdd, space]
  let op := setOpcode m (r 0) ptr (pos + 1 + k + n)
  have lengths : Mapped btcdAMD64NextBase btcdAMD64Next
      (setLengths op (r 0) n (cap - (pos + 1 + k))) := mapped_store text (by decide) sized
  x86_block lengths
  have second : btcdAMD64NextBase + (914#64 + (7#64 + 0x835d17)) = btcdAMD64Barrier := by decide
  have off : readLE op btcdAMD64Barrier 4 = 0 := (read_opcode flag m _ _).trans disabled
  rw [second, read_lengths flag, off, ite_eq_left (by decide)]
  x86_block lengths
  simp only [zeroAdd]
  apply returnPayload _ _ _ fs ra sp bp
  · exact mapped_store text (by decide) lengths
  · exact stack
  · exact (read_slice slot m ptr (r 1) (pos + 1 + k) n cap).trans saved
  · exact (read_slice ret m ptr (r 1) (pos + 1 + k) n cap).trans caller

private theorem prepend {s t : State} {post : State → Prop}
    (path : Reaches s t) (tail : Finishes t post) : Finishes s post := by
  obtain ⟨before, after, run, ok⟩ := tail
  exact ⟨before, after, path.trans run, ok⟩

/-- With sufficient stack and a disabled write barrier, Next returns true
on a complete PUSHDATA token, publishes the payload and skips its bytes. -/
theorem returns_prefixed (r : Nat → Word) (f : Flags) (m : Memory) (fs data : Word)
    (bytes : List UInt8) (pos cap k : Nat) (lt : pos < bytes.length) (bound : bytes.length < 2 ^ 31)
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
    (recordSlot : StackSlot (frame (r 4) + 72) (r 0) data btcdAMD64Slot btcdAMD64OpcodesBase
      btcdAMD64SuccessBase btcdAMD64Barrier bytes.length)
    (recordCode : Apart (frame (r 4) + 72) btcdAMD64NextBase btcdAMD64Next.size)
    (pref : Prefix bytes[pos] k)
    (full : pos + 1 + k + payloadLen m data pos k ≤ bytes.length) :
    let op := bytes[pos]
    let n := payloadLen m data pos k
    let address := payloadBase data pos k cap
    let ptr := record btcdAMD64OpcodesBase op
    let saved := store64 (advanced r m) (frame (r 4) + 120) (r 0)
    let heap := store64 saved (frame (r 4) + 72) ptr
    Finishes ⟨btcdAMD64NextBase, r, f, m, fs⟩ (fun t =>
      t.pc = readLE m (r 4) 8 ∧ t.regs 4 = r 4 + 8 ∧ t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧
      t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.regs 0 = 1 ∧
      t.mem = publishSlice heap (r 0) ptr address (pos + 1 + k) n cap ∧
      SliceResult m t.mem (r 0) data btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase
        btcdAMD64Barrier bytes pos cap (pos + 1 + k) n op address) := by
  dsimp only
  apply returns_of_width r f m fs data bytes pos lt (by omega) _ mapped stack code link.1
    input.view input.live link.2.1 safe text (active_of_index input.view lt bound input.clear)
  intro cur t sp bp tok thread loV hiV width
  have first : Mapped btcdAMD64NextBase btcdAMD64Next (advanced r m) :=
    mapped_store text (by decide) (mapped.afterStore 8 (r 5) code)
  have now : Input (advanced r m) (r 0) data btcdAMD64Slot btcdAMD64OpcodesBase
      btcdAMD64SuccessBase btcdAMD64Barrier bytes pos cap := input.advanced link safe flag _ _
  obtain ⟨head, path, branch⟩ := prefix_bounds width pref lt cap fits limit
    (by rw [tok]; exact now.capacity) first (by rw [sp]; exact extra) (by rw [sp]; exact recordCode)
    (by rw [sp, tok]; exact spill.1)
  apply prepend path
  let ptr := record btcdAMD64OpcodesBase bytes[pos]
  let firstSpill := store64 (advanced r m) (frame (r 4) + 120) (r 0)
  let mem := store64 firstSpill (frame (r 4) + 72) ptr
  have ready := (now.spill spill (r 0)).spill recordSlot ptr
  have image : Mapped btcdAMD64NextBase btcdAMD64Next mem :=
    (first.afterStore 8 _ extra).afterStore 8 _ recordCode
  have slot : frame (r 4) + 120 = r 4 + 8 := by
    unfold frame
    bv_decide
  have slot' : frame (r 4) + 72 = r 4 + (-40) := by
    unfold frame
    bv_decide
  have rbp : readLE mem (r 4 - 8) 8 = r 5 := by
    have gap : Apart (r 4 + 8) (r 4 + (-8)) 8 := DisjointRead.atOffsets _ (by decide)
    have gap' : Apart (r 4 + (-40)) (r 4 + (-8)) 8 := DisjointRead.atOffsets _ (by decide)
    rw [BitVec.add_neg_eq_sub (y := 8)] at gap gap'
    have keep : DisjointRead (r 0 + 32) 4 (r 4 - 8) 8 := link.1.flip.storeField 32 4 (by decide)
    unfold mem firstSpill
    rw [slot, slot']
    exact (gap'.read_store _ _).trans <| (gap.read_store _ _).trans <|
      (keep.read_store _ _).trans (readLE_store64 ..)
  have ra : readLE mem (r 4) 8 = readLE m (r 4) 8 := by
    have gap : Apart (r 4 + 8) (r 4 + 0#64) 8 := DisjointRead.atOffsets _ (by decide)
    have gap' : Apart (r 4 + (-40)) (r 4 + 0#64) 8 := DisjointRead.atOffsets _ (by decide)
    have apart : Apart (r 4 + (-8)) (r 4 + 0#64) 8 := DisjointRead.atOffsets _ (by decide)
    rw [BitVec.add_zero] at gap gap' apart
    rw [BitVec.add_neg_eq_sub] at apart
    unfold mem firstSpill
    rw [slot, slot', read_after_spill _ _ _ _ _ gap', read_after_spill _ _ _ _ _ gap, advanced,
      read_advanced apart (ret.storeField 32 4 (by decide))]
  have complete : k ≤ bytes.length - (pos + 1) := by omega
  have code' : Mapped btcdAMD64NextBase btcdAMD64Next head.mem := by
    rw [branch.2.1, sp, tok]
    exact image
  obtain ⟨⟨pc, mid, f', heap, fs'⟩, loads, loaded⟩ :=
    load_length branch pref lt fits limit complete code'
  apply prepend loads
  unfold AtLength at loaded
  simp only [sp, bp, tok, thread, loV, hiV] at loaded
  obtain ⟨rfl, rfl, seg, base, wd, room, remain, index, field, _, _, stack', _, receiver,
    g, low, high⟩ := loaded
  rw [payloadLen_eq input.view ready.view complete] at field
  obtain ⟨⟨q, regs, flags, out, z⟩, checks, checked⟩ :=
    payload_bounds mid f' mem fs' field remain (by omega) (by omega) image
  apply prepend checks
  simp only [ite_eq_left (show payloadLen m data pos k ≤ bytes.length - (pos + 1 + k) by omega)]
    at checked
  obtain ⟨rfl, rfl, rfl, rfl⟩ := checked
  have run := publishPayload regs flags mem z ptr pos k cap (payloadLen m data pos k)
    _ _ _ image (receiver.symm ▸ text) (receiver.symm ▸ link.1.flip) (receiver.symm ▸ ret)
    rbp ra stack' (receiver.symm ▸ flag) ready.disabled
    (by rw [receiver, stack']; exact recordSlot.1.flip) (by rw [stack']; exact readLE_store64 ..)
    limit (by omega) (by omega) index wd field room
  obtain ⟨before, after, steps, last, step, retPC, rsp, saved, goroutine, segment, l, h,
    ok, memory⟩ := run
  rw [receiver, base] at memory
  refine ⟨before, after, steps, last, step, retPC, rsp, saved, goroutine.trans g, segment.trans seg,
    l.trans low, h.trans high, ok, memory, ?_⟩
  rw [memory]
  have keep : Apart (frame (r 4) + 72) (r 0 + 32) 4 := recordSlot.1.field 32 4 (by decide)
  have ord := congrArg (BitVec.truncate 32) (keep.read_store firstSpill ptr)
  exact slice_result ready safe flag (ord.trans (spill_ordinal spill.1 (advanced_ordinal r m)))
    full bound (fun _ => payloadBase_eq (by omega)) (read_payload input.view pref full)

end BtcLean.Impl.ISA.X86.Next
