import BtcLean.Impl.ISA.RV64.Field

/-!
  # Complete PUSHDATA tokens on RV64

  The successful branch checks the computed slice against the capacity
  before publishing the length, capacity and backing pointer.

  Checked claims:
  * With sufficient stack and a disabled barrier, Next returns true on
    every complete length-prefixed push. The payload, cursor and suffix
    agree with the independent parser, including for an empty push.
-/

namespace BtcLean.Impl.ISA.RV64.Next

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 8192

private theorem returnPayload (cur : Nat → Word) (m : Memory) (ra sp g : Word)
    (mapped : Text.Mapped btcdRV64NextBase btcdRV64Next m)
    (stack : cur 2 = frame sp) (thread : cur 27 = g)
    (saved : readLE m (frame sp) 8 = ra) (aligned : ra &&& ~~~1 = ra) :
    Finishes ⟨btcdRV64NextBase + 886, cur, m⟩ (fun t => t.pc = ra ∧ t.regs 1 = ra ∧
      t.regs 2 = sp ∧ t.regs 27 = g ∧ t.regs 10 = 1 ∧ t.mem = m) := by
  have restored : frame sp + 104 = sp := by
    unfold frame
    rw [BitVec.add_assoc]
    exact BitVec.add_zero sp
  rv_block mapped
  rw [stack, saved, restored, aligned]
  exact ⟨rfl, rfl, rfl, thread, trivial⟩

private theorem publishPayload (r : Nat → Word) (m : Memory)
    (pos k cap n : Nat) (ra sp : Word)
    (mapped : Text.Mapped btcdRV64NextBase btcdRV64Next m)
    (text : DisjointRead (r 10) 88 btcdRV64NextBase btcdRV64Next.size)
    (slot : DisjointRead (r 10) 88 (frame sp) 8) (saved : readLE m (frame sp) 8 = ra)
    (stack : r 2 = frame sp) (aligned : ra &&& ~~~1 = ra)
    (flag : DisjointRead (r 10) 88 btcdRV64Barrier 4)
    (disabled : readLE m btcdRV64Barrier 4 = 0)
    (limit : cap < 2 ^ 63) (short : n < 2 ^ 31) (full : pos + 1 + k + n ≤ cap)
    (cursor : r 6 = word pos) (width : r 19 = -word k)
    (field : r 21 = word n) (space : r 18 = word (cap - (pos + 1 + k))) :
    Finishes ⟨btcdRV64NextBase + 796, r, m⟩ (fun t => t.pc = ra ∧ t.regs 1 = ra ∧
      t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 10 = 1 ∧
      t.mem = publishSlice m (r 10) (r 5) (r 9) (pos + 1 + k) n cap) := by
  have addr : btcdRV64NextBase + (808#64 + (0x7d1000 + -712)) = btcdRV64Barrier := by decide
  have read : DisjointRead (r 10 + 28) 4 btcdRV64Barrier 4 := flag.storeField 28 4 (by decide)
  have add : word pos + (word n - -word k + 1) = word (pos + 1 + k + n) := by
    have sum (a b : Nat) : word a + word b = word (a + b) := (BitVec.ofNat_add ..).symm
    rw [BitVec.sub_neg, sum, show word (n + k) + 1 = word (n + k + 1) from
      BitVec.ofNat_add_ofNat (n + k) 1, sum]
    congr 1
    omega
  rv_block mapped
  rw [cursor, width, field, add]
  have updated := mapped_store (off := 28) (n := 4) (v := word (pos + 1 + k + n))
    text (by decide) mapped
  rv_block updated
  rw [addr, read.read_store, disabled, ite_eq_left (by decide)]
  rv_block updated
  have published : Text.Mapped btcdRV64NextBase btcdRV64Next
      (setOpcode m (r 10) (r 5) (pos + 1 + k + n)) := mapped_store text (by decide) updated
  rv_block published
  have upper := payload_capacity full limit
  rw [field, extend_small short, space, ite_eq_right
    (fun h => Nat.not_lt.mpr upper (of_decide_eq_true h))]
  rv_block published
  have sized := mapped_store (off := 56) (n := 8) (v := word n) text (by decide) published
  rv_block sized
  rw [space]
  let op := setOpcode m (r 10) (r 5) (pos + 1 + k + n)
  have lengths : Text.Mapped btcdRV64NextBase btcdRV64Next
      (setLengths op (r 10) n (cap - (pos + 1 + k))) := mapped_store text (by decide) sized
  rv_block lengths
  have second : btcdRV64NextBase + (856#64 + (0x7d1000 + -760)) = btcdRV64Barrier := by decide
  have off : readLE op btcdRV64Barrier 4 = 0 := (read_opcode flag m _ _).trans disabled
  rw [second, read_lengths flag, off, ite_eq_left (by decide)]
  rv_block lengths
  apply returnPayload _ _ ra sp (r 27)
  · exact mapped_store text (by decide) lengths
  · exact stack
  · rfl
  · exact (read_slice slot m (r 5) (r 9) (pos + 1 + k) n cap).trans saved
  · exact aligned

/-- On a complete PUSHDATA token and with the write barrier disabled,
Next returns true and publishes the exact payload and its suffix. -/
theorem returns_prefixed (r : Nat → Word) (m : Memory) (data : Word)
    (bytes : List UInt8) (pos cap k : Nat) (lt : pos < bytes.length) (bound : bytes.length < 2 ^ 31)
    (fits : bytes.length ≤ cap) (limit : cap < 2 ^ 63)
    (mapped : Text.Mapped btcdRV64NextBase btcdRV64Next m)
    (stack : (readLE m (r 27 + 16) 8).toNat < (r 2).toNat)
    (aligned : r 1 &&& ~~~1 = r 1)
    (input : Input m (r 10) data btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase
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
    (full : pos + 1 + k + payloadLen m data pos k ≤ bytes.length) :
    let op := bytes[pos]
    let n := payloadLen m data pos k
    let address := payloadBase data pos k cap
    let heap := store64 (advanced r m) (frame (r 2) + 112) (r 10)
    Finishes ⟨btcdRV64NextBase, r, m⟩ (fun t =>
      t.pc = r 1 ∧ t.regs 1 = r 1 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.regs 10 = 1 ∧
      t.mem = publishSlice heap (r 10) (record btcdRV64OpcodesBase op) address (pos + 1 + k) n cap ∧
      SliceResult m t.mem (r 10) data btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase
        btcdRV64Barrier bytes pos cap (pos + 1 + k) n op address) := by
  dsimp only
  apply returns_of_width r m data bytes pos lt (by omega) _ mapped stack code link.1 aligned
    input.view input.live link.2.1 safe text (active_of_index input.view lt bound input.clear)
  intro cur t sp tok thread width
  have first : Text.Mapped btcdRV64NextBase btcdRV64Next (advanced r m) :=
    mapped_store text (by decide) (mapped.afterStore 8 (r 1) code)
  have now : Input (advanced r m) (r 10) data btcdRV64Slot btcdRV64OpcodesBase
      btcdRV64SuccessBase btcdRV64Barrier bytes pos cap := input.advanced link safe flag _ _
  obtain ⟨head, path, branch⟩ := prefix_bounds width pref lt cap fits limit
    (by rw [tok]; exact now.capacity) first (by rw [sp]; exact extra)
    (by rw [sp, tok]; exact spill.1)
  apply Finishes.prepend path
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
  apply Finishes.prepend loads
  unfold AtLength at loaded
  simp only [sp, tok, thread] at loaded
  obtain ⟨rfl, rfl, ptr, index, remain, base, room, wd, field, stack', receiver, g⟩ := loaded
  rw [payloadLen_eq input.view ready.view complete] at field
  obtain ⟨⟨q, regs, out⟩, checks, checked⟩ :=
    payload_bounds mid mem field remain (by omega) (by omega) image
  apply Finishes.prepend checks
  simp only [ite_eq_left (show payloadLen m data pos k ≤ bytes.length - (pos + 1 + k) by omega)]
    at checked
  obtain ⟨rfl, rfl, keep⟩ := checked
  have recv := (keep 10 (by decide) (by decide)).trans receiver
  have run := publishPayload regs mem pos k cap (payloadLen m data pos k) (r 1) (r 2)
    image (recv.symm ▸ text) (recv.symm ▸ link.1.flip) ra
    ((keep 2 (by decide) (by decide)).trans stack') aligned (recv.symm ▸ flag) ready.disabled
    limit (by omega) (by omega) ((keep 6 (by decide) (by decide)).trans index)
    ((keep 19 (by decide) (by decide)).trans wd) ((keep 21 (by decide) (by decide)).trans field)
    ((keep 18 (by decide) (by decide)).trans room)
  obtain ⟨before, after, steps, last, step, retPC, saved, rsp, goroutine, ok, memory⟩ := run
  rw [recv, keep 5 (by decide) (by decide), ptr, keep 9 (by decide) (by decide), base] at memory
  rw [keep 27 (by decide) (by decide), g] at goroutine
  refine ⟨before, after, steps, last, step, retPC, saved, rsp, goroutine, ok, memory, ?_⟩
  rw [memory]
  exact slice_result ready safe flag (spill_ordinal spill.1 (advanced_ordinal r m))
    full bound (fun _ => payloadBase_eq (by omega)) (read_payload input.view pref full)

end BtcLean.Impl.ISA.RV64.Next
