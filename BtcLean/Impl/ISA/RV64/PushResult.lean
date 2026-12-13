import BtcLean.Impl.ISA.RV64.PushEntry

/-!
  # Complete pushes with the RV64 barrier enabled

  Checked claims:
  * Given sufficient stack, a live cursor and the stated reservation
    contracts, Next returns true for any complete direct or prefixed
    push and publishes the token and suffix from the parser.
  * Both linked returns preserve protected reads disjoint from the
    receiver and the local stack slots.
-/

namespace BtcLean.Impl.ISA.RV64.Next

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.Tokenizer

open BtcLean.Script
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.Barrier (CursorAfter)

set_option maxRecDepth 8192

/-- The scanner may rely on every protected read disjoint from the receiver and
the two stack slots used by a successful call. -/
def Kept (guard : Word → Prop) (r : Nat → Word) (before after : Memory) : Prop :=
  ∀ (a : Word) (n : Nat), Span guard a n → DisjointRead (r 10) 88 a n → Apart (frame (r 2)) a n →
    Apart (frame (r 2) + 112) a n → readLE after a n = readLE before a n

/-- A protected word outside the local writes of a successful read. -/
def StableWord (guard : Word → Prop) (r : Nat → Word) (a : Word) : Prop :=
  Span guard a 8 ∧ DisjointRead (r 10) 88 a 8 ∧ Apart (frame (r 2)) a 8 ∧
  Apart (frame (r 2) + 112) a 8

variable {respond : State → Option State} {guard : Word → Prop}
  {token : Token} {rest : List UInt8}

section

variable (r : Nat → Word) (m : Memory) (data : Word)
    (bytes : List UInt8) (pos cap : Nat) (lt : pos < bytes.length) (bound : bytes.length < 2 ^ 31)
    (fits : bytes.length ≤ cap) (limit : cap < 2 ^ 63)
    (mapped : Text.Mapped btcdRV64NextBase btcdRV64Next m)
    (stack : (readLE m (r 27 + 16) 8).toNat < (r 2).toNat)
    (aligned : r 1 &&& ~~~1 = r 1)
    (input : LiveCursor m (r 10) data btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase
      btcdRV64Barrier bytes pos cap)
    (link : StackSlot (frame (r 2)) (r 10) data btcdRV64Slot btcdRV64OpcodesBase
      btcdRV64SuccessBase btcdRV64Barrier bytes.length)
    (spill : StackSlot (frame (r 2) + 112) (r 10) data btcdRV64Slot btcdRV64OpcodesBase
      btcdRV64SuccessBase btcdRV64Barrier bytes.length)
    (safe : OutsideTables (r 10) 88 data bytes.length
      btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase)
    (flag : DisjointRead (r 10) 88 btcdRV64Barrier 4)
    (code : Apart (frame (r 2)) btcdRV64NextBase btcdRV64Next.size)
    (text : DisjointRead (r 10) 88 btcdRV64NextBase btcdRV64Next.size)
    (extra : Apart (frame (r 2) + 112) btcdRV64NextBase btcdRV64Next.size)
    (lo : 1 ≤ bytes[pos].toNat) (small : bytes[pos].toNat ≤ 75)
    (full : bytes[pos].toNat ≤ bytes.length - (pos + 1))
    (live : PushFrame guard (r 2) (r 10) data bytes.length)
    (service : PushBarrier respond guard r m false bytes[pos] (pos + 1)
      bytes[pos].toNat cap)
    (parsed : Token.read bytes[pos] (bytes.drop (pos + 1)) = some (token, rest))

include r m data bytes pos cap lt bound fits limit mapped stack aligned input link spill safe
  flag code text extra lo small full live service parsed

/-- A direct push publishes the parsed token and leaves the current
processor's cursor in range, given a protected pointer chain. -/
theorem returns_direct_enabled_cursor :
    Run (Barrier.FlushCall respond) ⟨btcdRV64NextBase, r, m⟩ (fun t =>
      (t.pc = r 1 ∧ t.regs 1 = r 1 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.regs 10 = 1 ∧
       Kept guard r m t.mem ∧
       Emitted m t.mem (r 10) data btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase
         btcdRV64Barrier bytes pos cap token rest) ∧
      CursorAfter (StableWord guard r) m t.mem (r 27)) := by
  apply run_of_width r m data bytes pos lt (by omega) _ mapped stack code link.1
    input.view input.live link.2.1 safe text (active_of_index input.view lt bound input.clear)
  intro cur t sp tok thread width
  have first : Text.Mapped btcdRV64NextBase btcdRV64Next (advanced r m) :=
    mapped_store text (by decide) (mapped.afterStore 8 (r 1) code)
  have now : LiveCursor (advanced r m) (r 10) data btcdRV64Slot btcdRV64OpcodesBase
      btcdRV64SuccessBase btcdRV64Barrier bytes pos cap := input.advanced link safe flag _ _
  obtain ⟨⟨pc, regs, heap⟩, path, branch⟩ := direct_bounds width lo small lt cap fits limit
    (by rw [tok]; exact now.capacity) first (by rw [sp]; exact extra)
    (by rw [sp, tok]; exact spill.1)
  apply WithCalls.prepend (Through.native path)
  unfold AtDirect at branch
  simp only [sp, tok, thread, ite_eq_left full] at branch
  obtain ⟨rfl, rfl, ptr, index, _, data', wd, space, stack', receiver, g⟩ := branch
  let mem := store64 (advanced r m) (frame (r 2) + 112) (r 10)
  have ready := now.spill spill (r 10)
  have image : Text.Mapped btcdRV64NextBase btcdRV64Next mem := first.afterStore 8 _ extra
  have ra : readLE mem (frame (r 2)) 8 = r 1 := by
    have apart : Apart (frame (r 2) + 112) (frame (r 2) + 0#64) 8 :=
      DisjointRead.atOffsets _ (by decide)
    rw [BitVec.add_zero] at apart
    have keep : DisjointRead (r 10 + 32) 4 (frame (r 2)) 8 :=
      link.1.flip.storeField 32 4 (by decide)
    exact (apart.read_store _ _).trans ((keep.read_store _ _).trans (readLE_store64 ..))
  have table : DisjointRead (regs 10) 88 (regs 5 + 24) 8 := by
    rw [receiver, ptr]
    exact safe.width _
  have reload : readLE mem (regs 5 + 24) 8 = word (bytes[pos].toNat + 1) := by
    rw [ptr]
    exact (ready.live.2 bytes[pos]).2.1.trans (direct_width small)
  have run := enabledDirect_cursor regs mem data pos bytes.length cap bytes[pos].toNat (r 1) (r 2)
    image (receiver.symm ▸ text) (receiver.symm ▸ link.1.flip) ra stack' aligned
    (receiver.symm ▸ flag) ready.enabled table reload lt fits limit full index data' wd space
    (receiver.symm ▸ live.input.receiver) live.image live.flag live.back
    (by rw [ptr]; exact live.input.width _)
    (by rw [stack', g, receiver, ptr]; exact service)
  apply WithCalls.map run
  rintro t ⟨⟨retPC, saved, rsp, goroutine, ok, same, preserved⟩, within⟩
  rw [receiver, ptr] at same preserved
  rw [receiver, g] at within
  have valid : CursorAfter (StableWord guard r) m t.mem (r 27) := by
    apply within.prepend
    rintro a ⟨span, obj, slot', extra'⟩
    refine ⟨⟨span, obj⟩, ?_⟩
    unfold mem
    rw [extra'.read_store]
    exact read_advanced slot' (obj.storeField 32 4 (by decide)) m _ _
  refine ⟨⟨retPC, saved, rsp, goroutine.trans g, ok, ?_, ?_⟩, valid⟩
  · intro a n covered obj saved' extra'
    rw [preserved.read covered, read_push obj, extra'.read_store]
    exact read_advanced saved' (obj.storeField 32 4 (by decide)) m _ _
  · exact emitted_slice ready safe flag (spill_ordinal spill.1 (advanced_ordinal r m))
      (by omega) (by omega) bound (fun _ => rfl) (read_direct_at small full)
      parsed live.input live.flag same preserved

/-- A complete direct push at a live cursor returns true and
publishes precisely the bytes selected by the independent reader. -/
theorem returns_direct_enabled :
    Run (Barrier.FlushCall respond) ⟨btcdRV64NextBase, r, m⟩ (fun t =>
      t.pc = r 1 ∧ t.regs 1 = r 1 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.regs 10 = 1 ∧
      Kept guard r m t.mem ∧
      Emitted m t.mem (r 10) data btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase
        btcdRV64Barrier bytes pos cap token rest) := by
  apply WithCalls.map (returns_direct_enabled_cursor r m data bytes pos cap lt bound fits
    limit mapped stack aligned input link spill safe flag code text extra lo small full live
    service parsed)
  exact fun _ result => result.1

end

section

variable (r : Nat → Word) (m : Memory) (data : Word)
    (bytes : List UInt8) (pos cap k : Nat) (lt : pos < bytes.length) (bound : bytes.length < 2 ^ 31)
    (fits : bytes.length ≤ cap) (limit : cap < 2 ^ 63)
    (mapped : Text.Mapped btcdRV64NextBase btcdRV64Next m)
    (stack : (readLE m (r 27 + 16) 8).toNat < (r 2).toNat)
    (aligned : r 1 &&& ~~~1 = r 1)
    (input : LiveCursor m (r 10) data btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase
      btcdRV64Barrier bytes pos cap)
    (link : StackSlot (frame (r 2)) (r 10) data btcdRV64Slot btcdRV64OpcodesBase
      btcdRV64SuccessBase btcdRV64Barrier bytes.length)
    (spill : StackSlot (frame (r 2) + 112) (r 10) data btcdRV64Slot btcdRV64OpcodesBase
      btcdRV64SuccessBase btcdRV64Barrier bytes.length)
    (safe : OutsideTables (r 10) 88 data bytes.length
      btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase)
    (flag : DisjointRead (r 10) 88 btcdRV64Barrier 4)
    (code : Apart (frame (r 2)) btcdRV64NextBase btcdRV64Next.size)
    (text : DisjointRead (r 10) 88 btcdRV64NextBase btcdRV64Next.size)
    (extra : Apart (frame (r 2) + 112) btcdRV64NextBase btcdRV64Next.size)
    (pref : Prefix bytes[pos] k)
    (full : pos + 1 + k + payloadLen m data pos k ≤ bytes.length)
    (live : PushFrame guard (r 2) (r 10) data bytes.length)
    (service : PushBarrier respond guard r m true bytes[pos] (pos + 1 + k)
      (payloadLen m data pos k) cap)
    (parsed : Token.read bytes[pos] (bytes.drop (pos + 1)) = some (token, rest))

include r m data bytes pos cap k lt bound fits limit mapped stack aligned input link spill
  safe flag code text extra pref full live service parsed

/-- A prefixed push publishes the parsed token and leaves the current
processor's cursor in range, given a protected pointer chain. -/
theorem returns_prefixed_enabled_cursor :
    Run (Barrier.FlushCall respond) ⟨btcdRV64NextBase, r, m⟩ (fun t =>
      (t.pc = r 1 ∧ t.regs 1 = r 1 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.regs 10 = 1 ∧
       Kept guard r m t.mem ∧
       Emitted m t.mem (r 10) data btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase
         btcdRV64Barrier bytes pos cap token rest) ∧
      CursorAfter (StableWord guard r) m t.mem (r 27)) := by
  apply run_of_width r m data bytes pos lt (by omega) _ mapped stack code link.1
    input.view input.live link.2.1 safe text (active_of_index input.view lt bound input.clear)
  intro cur t sp tok thread width
  have first : Text.Mapped btcdRV64NextBase btcdRV64Next (advanced r m) :=
    mapped_store text (by decide) (mapped.afterStore 8 (r 1) code)
  have now : LiveCursor (advanced r m) (r 10) data btcdRV64Slot btcdRV64OpcodesBase
      btcdRV64SuccessBase btcdRV64Barrier bytes pos cap := input.advanced link safe flag _ _
  obtain ⟨head, path, branch⟩ := prefix_bounds width pref lt cap fits limit
    (by rw [tok]; exact now.capacity) first (by rw [sp]; exact extra)
    (by rw [sp, tok]; exact spill.1)
  apply WithCalls.prepend (Through.native path)
  let mem := store64 (advanced r m) (frame (r 2) + 112) (r 10)
  have ready := now.spill spill (r 10)
  have image : Text.Mapped btcdRV64NextBase btcdRV64Next mem := first.afterStore 8 _ extra
  have ra : readLE mem (frame (r 2)) 8 = r 1 := by
    have apart : Apart (frame (r 2) + 112) (frame (r 2) + 0#64) 8 :=
      DisjointRead.atOffsets _ (by decide)
    rw [BitVec.add_zero] at apart
    have keep : DisjointRead (r 10 + 32) 4 (frame (r 2)) 8 :=
      link.1.flip.storeField 32 4 (by decide)
    exact (apart.read_store _ _).trans ((keep.read_store _ _).trans (readLE_store64 ..))
  have complete : k ≤ bytes.length - (pos + 1) := by omega
  have code' : Text.Mapped btcdRV64NextBase btcdRV64Next head.mem := by
    rw [branch.2.1, sp, tok]
    exact image
  obtain ⟨⟨pc, mid, heap⟩, loads, loaded⟩ :=
    load_length branch pref lt fits limit complete code'
  apply WithCalls.prepend (Through.native loads)
  unfold AtLength at loaded
  simp only [sp, tok, thread] at loaded
  obtain ⟨rfl, rfl, ptr, index, remain, base, room, wd, field, stack', receiver, g⟩ := loaded
  rw [payloadLen_eq input.view ready.view complete] at field
  obtain ⟨⟨q, regs, out⟩, checks, checked⟩ :=
    payload_bounds mid mem field remain (by omega) (by omega) image
  apply WithCalls.prepend (Through.native checks)
  simp only [ite_eq_left (show payloadLen m data pos k ≤ bytes.length - (pos + 1 + k) by omega)]
    at checked
  obtain ⟨rfl, rfl, keep⟩ := checked
  have recv := (keep 10 (by decide) (by decide)).trans receiver
  have run := enabledPrefix_cursor regs mem pos k cap (payloadLen m data pos k) (r 1) (r 2)
    image (recv.symm ▸ text) (recv.symm ▸ link.1.flip) ra
    ((keep 2 (by decide) (by decide)).trans stack') aligned (recv.symm ▸ flag) ready.enabled
    limit (by omega) (by omega) ((keep 6 (by decide) (by decide)).trans index)
    ((keep 19 (by decide) (by decide)).trans wd) ((keep 21 (by decide) (by decide)).trans field)
    ((keep 18 (by decide) (by decide)).trans room)
    (recv.symm ▸ live.input.receiver) live.image live.flag live.back
    (by rw [keep 2 (by decide) (by decide), stack', keep 27 (by decide) (by decide), g,
        recv, keep 5 (by decide) (by decide), ptr]
        exact service)
  apply WithCalls.map run
  rintro t ⟨⟨retPC, saved, rsp, goroutine, ok, same, preserved⟩, within⟩
  rw [recv, keep 5 (by decide) (by decide), ptr,
    keep 9 (by decide) (by decide), base] at same preserved
  rw [keep 27 (by decide) (by decide)] at goroutine
  rw [recv, keep 27 (by decide) (by decide), g] at within
  have valid : CursorAfter (StableWord guard r) m t.mem (r 27) := by
    apply within.prepend
    rintro a ⟨span, obj, slot', extra'⟩
    refine ⟨⟨span, obj⟩, ?_⟩
    unfold mem
    rw [extra'.read_store]
    exact read_advanced slot' (obj.storeField 32 4 (by decide)) m _ _
  refine ⟨⟨retPC, saved, rsp, goroutine.trans g, ok, ?_, ?_⟩, valid⟩
  · intro a n covered obj saved' extra'
    rw [preserved.read covered, read_slice obj, extra'.read_store]
    exact read_advanced saved' (obj.storeField 32 4 (by decide)) m _ _
  · exact emitted_slice ready safe flag (spill_ordinal spill.1 (advanced_ordinal r m))
      (by omega) full bound (fun _ => payloadBase_eq (by omega)) (read_payload input.view pref full)
      parsed live.input live.flag same preserved

/-- A complete length-prefixed push at a live cursor returns true and
publishes precisely the bytes selected by the independent reader. -/
theorem returns_prefixed_enabled :
    Run (Barrier.FlushCall respond) ⟨btcdRV64NextBase, r, m⟩ (fun t =>
      t.pc = r 1 ∧ t.regs 1 = r 1 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.regs 10 = 1 ∧
      Kept guard r m t.mem ∧
      Emitted m t.mem (r 10) data btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase
        btcdRV64Barrier bytes pos cap token rest) := by
  apply WithCalls.map (returns_prefixed_enabled_cursor r m data bytes pos cap k lt bound fits
    limit mapped stack aligned input link spill safe flag code text extra pref full live
    service parsed)
  exact fun _ result => result.1

end

end BtcLean.Impl.ISA.RV64.Next
