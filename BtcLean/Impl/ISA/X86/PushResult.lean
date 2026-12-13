import BtcLean.Impl.ISA.X86.PushEntry

/-!
  # Complete pushes with the x86-64 barrier enabled

  Checked claims:
  * Given sufficient stack, a live cursor and the stated reservation
    contracts, Next returns true for any complete direct or prefixed
    push and publishes the token and suffix from the parser.
  * Both linked returns preserve protected reads disjoint from the
    receiver and the local stack slots.
-/

namespace BtcLean.Impl.ISA.X86.Next

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE store64 Apart DisjointRead
  readLE_store64 read_after_spill)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.Tokenizer

open BtcLean.Script
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.Barrier (CursorAfter)

set_option maxRecDepth 8192

/-- The scanner may rely on every protected read disjoint from the receiver and
the three stack slots used by a successful call. -/
def Kept (guard : Word → Prop) (r : Nat → Word) (before after : Memory) : Prop :=
  ∀ (a : Word) (n : Nat), Span guard a n → DisjointRead (r 0) 88 a n → Apart (r 4 - 8) a n →
    Apart (frame (r 4) + 120) a n → Apart (frame (r 4) + 72) a n →
    readLE after a n = readLE before a n

/-- A protected word outside the local writes of a successful read. -/
def StableWord (guard : Word → Prop) (r : Nat → Word) (a : Word) : Prop :=
  Span guard a 8 ∧ DisjointRead (r 0) 88 a 8 ∧ Apart (r 4 - 8) a 8 ∧
  Apart (frame (r 4) + 120) a 8 ∧ Apart (frame (r 4) + 72) a 8

variable {respond : State → Option State} {guard : Word → Prop}
  {token : Token} {rest : List UInt8}

section

variable (r : Nat → Word) (f : Flags) (m : Memory) (fs data : Word)
    (bytes : List UInt8) (pos cap : Nat) (lt : pos < bytes.length) (bound : bytes.length < 2 ^ 31)
    (fits : bytes.length ≤ cap) (limit : cap < 2 ^ 63)
    (mapped : Mapped btcdAMD64NextBase btcdAMD64Next m)
    (stack : (readLE m (r 14 + 16) 8).toNat < (r 4).toNat)
    (ret : DisjointRead (r 0) 88 (r 4) 8)
    (input : LiveCursor m (r 0) data btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase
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
    (full : bytes[pos].toNat ≤ bytes.length - (pos + 1))
    (zeroL : r 46 = 0) (zeroH : r 47 = 0)
    (live : PushFrame guard (r 4) (r 0) data bytes.length)
    (service : PushBarrier respond guard r m fs false bytes[pos] (pos + 1)
      bytes[pos].toNat cap)
    (parsed : Token.read bytes[pos] (bytes.drop (pos + 1)) = some (token, rest))

include r f m fs data bytes pos cap lt bound fits limit mapped stack ret input link spill
  safe flag code text extra lo small full zeroL zeroH live service parsed

/-- A direct push publishes the parsed token and leaves the current
processor's cursor in range, given a protected pointer chain. -/
theorem returns_direct_enabled_cursor :
    Run (Barrier.FlushCall respond) ⟨btcdAMD64NextBase, r, f, m, fs⟩ (fun t =>
      (t.pc = readLE m (r 4) 8 ∧ t.regs 4 = r 4 + 8 ∧ t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧
       t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.regs 0 = 1 ∧
       Kept guard r m t.mem ∧
       Emitted m t.mem (r 0) data btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase
         btcdAMD64Barrier bytes pos cap token rest) ∧
      CursorAfter (StableWord guard r) m t.mem (r 14)) := by
  apply run_of_width r f m fs data bytes pos lt (by omega) _ mapped stack code link.1
    input.view input.live link.2.1 safe text (active_of_index input.view lt bound input.clear)
  intro cur t sp bp tok thread loV hiV width
  have first : Mapped btcdAMD64NextBase btcdAMD64Next (advanced r m) :=
    mapped_store text (by decide) (mapped.afterStore 8 (r 5) code)
  have now : LiveCursor (advanced r m) (r 0) data btcdAMD64Slot btcdAMD64OpcodesBase
      btcdAMD64SuccessBase btcdAMD64Barrier bytes pos cap := input.advanced link safe flag _ _
  obtain ⟨⟨pc, regs, flags, heap, fs'⟩, path, branch⟩ :=
    direct_bounds width lo small lt cap fits limit
    (by rw [tok]; exact now.capacity) first (by rw [sp]; exact extra)
    (by rw [sp, tok]; exact spill.1)
  apply WithCalls.prepend (Through.native path)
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
  have run := enabledDirect_cursor regs flags mem fs' data pos bytes.length cap bytes[pos].toNat
    _ _ _ image (receiver.symm ▸ text) (receiver.symm ▸ link.1.flip) (receiver.symm ▸ ret)
    rbp ra stack' (receiver.symm ▸ flag) ready.enabled table reload address
    lt fits limit bound full cursor data' index wd space
    (receiver.symm ▸ live.input.receiver) live.image live.flag live.back
    live.link (low.trans zeroL) (high.trans zeroH)
    (by rw [ptr]; exact live.input.width _)
    (by rw [stack', g, receiver, ptr]; exact service)
  apply WithCalls.map run
  rintro t ⟨⟨retPC, rsp, saved, goroutine, segOut, l, h, ok, same, preserved⟩, within⟩
  rw [receiver, ptr] at same preserved
  rw [receiver, g] at within
  have valid : CursorAfter (StableWord guard r) m t.mem (r 14) := by
    apply within.prepend
    rintro a ⟨span, obj, slot', extra', _⟩
    refine ⟨⟨span, obj⟩, ?_⟩
    unfold mem
    rw [extra'.read_store]
    exact read_advanced slot' (obj.storeField 32 4 (by decide)) m _ _
  refine ⟨⟨retPC, rsp, saved, goroutine.trans g,
    segOut, l.trans low, h.trans high, ok, ?_, ?_⟩, valid⟩
  · intro a n covered obj saved' extra' _
    rw [preserved.read covered, read_push obj, extra'.read_store]
    exact read_advanced saved' (obj.storeField 32 4 (by decide)) m _ _
  · exact emitted_slice ready safe flag (spill_ordinal spill.1 (advanced_ordinal r m))
      (by omega) (by omega) bound (fun _ => rfl) (read_direct_at small full)
      parsed live.input live.flag same preserved

/-- A complete direct push at a live cursor returns true and
publishes precisely the bytes selected by the independent reader. -/
theorem returns_direct_enabled :
    Run (Barrier.FlushCall respond) ⟨btcdAMD64NextBase, r, f, m, fs⟩ (fun t =>
      t.pc = readLE m (r 4) 8 ∧ t.regs 4 = r 4 + 8 ∧ t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧
      t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.regs 0 = 1 ∧
      Kept guard r m t.mem ∧
      Emitted m t.mem (r 0) data btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase
        btcdAMD64Barrier bytes pos cap token rest) := by
  apply WithCalls.map (returns_direct_enabled_cursor r f m fs data bytes pos cap lt bound
    fits limit mapped stack ret input link spill safe flag code text extra lo small full
    zeroL zeroH live service parsed)
  exact fun _ result => result.1

end

section

variable (r : Nat → Word) (f : Flags) (m : Memory) (fs data : Word)
    (bytes : List UInt8) (pos cap k : Nat) (lt : pos < bytes.length) (bound : bytes.length < 2 ^ 31)
    (fits : bytes.length ≤ cap) (limit : cap < 2 ^ 63)
    (mapped : Mapped btcdAMD64NextBase btcdAMD64Next m)
    (stack : (readLE m (r 14 + 16) 8).toNat < (r 4).toNat)
    (ret : DisjointRead (r 0) 88 (r 4) 8)
    (input : LiveCursor m (r 0) data btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase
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
    (full : pos + 1 + k + payloadLen m data pos k ≤ bytes.length)
    (zeroL : r 46 = 0) (zeroH : r 47 = 0)
    (live : PushFrame guard (r 4) (r 0) data bytes.length)
    (service : PushBarrier respond guard r m fs true bytes[pos] (pos + 1 + k)
      (payloadLen m data pos k) cap)
    (parsed : Token.read bytes[pos] (bytes.drop (pos + 1)) = some (token, rest))

include r f m fs data bytes pos cap k lt bound fits limit mapped stack ret input link spill
  safe flag code text extra recordSlot recordCode pref full zeroL zeroH live service parsed

/-- A prefixed push publishes the parsed token and leaves the current
processor's cursor in range, given a protected pointer chain. -/
theorem returns_prefixed_enabled_cursor :
    Run (Barrier.FlushCall respond) ⟨btcdAMD64NextBase, r, f, m, fs⟩ (fun t =>
      (t.pc = readLE m (r 4) 8 ∧ t.regs 4 = r 4 + 8 ∧ t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧
       t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.regs 0 = 1 ∧
       Kept guard r m t.mem ∧
       Emitted m t.mem (r 0) data btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase
         btcdAMD64Barrier bytes pos cap token rest) ∧
      CursorAfter (StableWord guard r) m t.mem (r 14)) := by
  apply run_of_width r f m fs data bytes pos lt (by omega) _ mapped stack code link.1
    input.view input.live link.2.1 safe text (active_of_index input.view lt bound input.clear)
  intro cur t sp bp tok thread loV hiV width
  have first : Mapped btcdAMD64NextBase btcdAMD64Next (advanced r m) :=
    mapped_store text (by decide) (mapped.afterStore 8 (r 5) code)
  have now : LiveCursor (advanced r m) (r 0) data btcdAMD64Slot btcdAMD64OpcodesBase
      btcdAMD64SuccessBase btcdAMD64Barrier bytes pos cap := input.advanced link safe flag _ _
  obtain ⟨head, path, branch⟩ := prefix_bounds width pref lt cap fits limit
    (by rw [tok]; exact now.capacity) first (by rw [sp]; exact extra) (by rw [sp]; exact recordCode)
    (by rw [sp, tok]; exact spill.1)
  apply WithCalls.prepend (Through.native path)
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
  apply WithCalls.prepend (Through.native loads)
  unfold AtLength at loaded
  simp only [sp, bp, tok, thread, loV, hiV] at loaded
  obtain ⟨rfl, rfl, seg, base, wd, room, remain, index, field, _, _, stack', _, receiver,
    g, low, high⟩ := loaded
  rw [payloadLen_eq input.view ready.view complete] at field
  obtain ⟨⟨q, regs, flags, out, z⟩, checks, checked⟩ :=
    payload_bounds mid f' mem fs' field remain (by omega) (by omega) image
  apply WithCalls.prepend (Through.native checks)
  simp only [ite_eq_left (show payloadLen m data pos k ≤ bytes.length - (pos + 1 + k) by omega)]
    at checked
  obtain ⟨rfl, rfl, rfl, rfl⟩ := checked
  have run := enabledPrefix_cursor regs flags mem z ptr pos k cap (payloadLen m data pos k)
    _ _ _ image (receiver.symm ▸ text) (receiver.symm ▸ link.1.flip) (receiver.symm ▸ ret)
    rbp ra stack' (receiver.symm ▸ flag) ready.enabled
    (by rw [receiver, stack']; exact recordSlot.1.flip) (by rw [stack']; exact readLE_store64 ..)
    limit (by omega) (by omega) index wd field room
    (receiver.symm ▸ live.input.receiver) live.image live.flag live.back
    live.link (low.trans zeroL) (high.trans zeroH)
    (by rw [stack']; exact live.record)
    (by rw [stack', g, receiver, seg]; exact service)
  apply WithCalls.map run
  rintro t ⟨⟨retPC, rsp, saved, goroutine, segOut, l, h, ok, same, preserved⟩, within⟩
  rw [receiver, base] at same preserved
  rw [receiver, g] at within
  have valid : CursorAfter (StableWord guard r) m t.mem (r 14) := by
    apply within.prepend
    rintro a ⟨span, obj, slot', extra', savedSlot⟩
    refine ⟨⟨span, obj⟩, ?_⟩
    unfold mem firstSpill
    rw [savedSlot.read_store, extra'.read_store]
    exact read_advanced slot' (obj.storeField 32 4 (by decide)) m _ _
  refine ⟨⟨retPC, rsp, saved, goroutine.trans g,
    segOut.trans seg, l.trans low, h.trans high, ok, ?_, ?_⟩, valid⟩
  · intro a n covered obj saved' extra' recordSlot'
    rw [preserved.read covered, read_slice obj, recordSlot'.read_store, extra'.read_store]
    exact read_advanced saved' (obj.storeField 32 4 (by decide)) m _ _
  · have unchanged : Apart (frame (r 4) + 72) (r 0 + 32) 4 :=
      recordSlot.1.field 32 4 (by decide)
    have ord := congrArg (BitVec.truncate 32) (unchanged.read_store firstSpill ptr)
    exact emitted_slice ready safe flag
      (ord.trans (spill_ordinal spill.1 (advanced_ordinal r m)))
      (by omega) full bound (fun _ => payloadBase_eq (by omega)) (read_payload input.view pref full)
      parsed live.input live.flag same preserved

/-- A complete length-prefixed push at a live cursor returns true and
publishes precisely the bytes selected by the independent reader. -/
theorem returns_prefixed_enabled :
    Run (Barrier.FlushCall respond) ⟨btcdAMD64NextBase, r, f, m, fs⟩ (fun t =>
      t.pc = readLE m (r 4) 8 ∧ t.regs 4 = r 4 + 8 ∧ t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧
      t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.regs 0 = 1 ∧
      Kept guard r m t.mem ∧
      Emitted m t.mem (r 0) data btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase
        btcdAMD64Barrier bytes pos cap token rest) := by
  apply WithCalls.map (returns_prefixed_enabled_cursor r f m fs data bytes pos cap k lt bound
    fits limit mapped stack ret input link spill safe flag code text extra recordSlot
    recordCode pref full zeroL zeroH live service parsed)
  exact fun _ result => result.1

end

end BtcLean.Impl.ISA.X86.Next
