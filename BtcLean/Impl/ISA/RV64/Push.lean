import BtcLean.Impl.ISA.RV64.Direct
import BtcLean.Impl.ISA.Push

/-!
  # Successful RV64 direct pushes

  After the bounds check the linked Go code reloads the selected
  record, checks the payload slice and reads the runtime flag again.

  Checked claims:
  * With the barrier disabled, a complete OP_DATA_1 through OP_DATA_75
    returns true, advances the cursor and publishes the Lean payload.
    The trace starts at Next and returns to the saved caller PC.
-/

namespace BtcLean.Impl.ISA.RV64.Next

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 8192

private theorem returnPush (cur : Nat → Word) (m : Memory) (ra sp g : Word)
    (mapped : Text.Mapped btcdRV64NextBase btcdRV64Next m)
    (stack : cur 2 = frame sp) (thread : cur 27 = g)
    (saved : readLE m (frame sp) 8 = ra) (aligned : ra &&& ~~~1 = ra) :
    Finishes ⟨btcdRV64NextBase + 338, cur, m⟩ (fun t => t.pc = ra ∧ t.regs 1 = ra ∧
      t.regs 2 = sp ∧ t.regs 27 = g ∧ t.regs 10 = 1 ∧ t.mem = m) := by
  have restored : frame sp + 104 = sp := by
    unfold frame
    rw [BitVec.add_assoc]
    exact BitVec.add_zero sp
  rv_block mapped
  rw [stack, saved, restored, aligned]
  exact ⟨rfl, rfl, rfl, thread, trivial⟩

private theorem publishDirect (r : Nat → Word) (m : Memory) (data : Word)
    (pos size cap n : Nat) (ra sp : Word)
    (mapped : Text.Mapped btcdRV64NextBase btcdRV64Next m)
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
    Finishes ⟨btcdRV64NextBase + 236, r, m⟩ (fun t => t.pc = ra ∧ t.regs 1 = ra ∧
      t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 10 = 1 ∧
      t.mem = pushMemory m (r 10) (r 5) data (pos + 1) n cap) := by
  have addr : btcdRV64NextBase + (242#64 + (0x7c3000 + 0x1e6)) = btcdRV64Barrier := by decide
  have read : DisjointRead (r 10 + 28) 4 btcdRV64Barrier 4 := flag.storeField 28 4 (by decide)
  have add : word pos + word (n + 1) = word (pos + 1 + n) := by
    rw [word, word, word, ← BitVec.ofNat_add]
    congr 1
    omega
  rv_block mapped
  rw [cursor, width, add]
  have updated := mapped_store (off := 28) (n := 4) (v := word (pos + 1 + n))
    text (by decide) mapped
  rv_block updated
  rw [addr, read.read_store, disabled, ite_eq_left (by decide)]
  rv_block updated
  have published : Text.Mapped btcdRV64NextBase btcdRV64Next
      (setOpcode m (r 10) (r 5) (pos + 1 + n)) := mapped_store text (by decide) updated
  rv_block published
  obtain ⟨upper, lower⟩ := slice_bounds lt fits bound full
  rw [read_opcode table, reload, space, ite_eq_right
    (fun h => Nat.not_lt.mpr upper (of_decide_eq_true h))]
  rv_block published
  change (1 : Word).toNat ≤ (word (n + 1)).toNat at lower
  rw [ite_eq_right (fun h => Nat.not_lt.mpr lower (of_decide_eq_true h))]
  rv_block published
  rw [word_pred]
  have sized := mapped_store (off := 56) (n := 8) (v := word n) text (by decide) published
  rv_block sized
  rw [space]
  have rem : word (cap - pos) + (-1) = word (cap - (pos + 1)) := by
    rw [BitVec.add_neg_eq_sub, ← Nat.sub_sub]
    exact word_sub (by omega : 1 ≤ cap - pos)
  rw [rem]
  let op := setOpcode m (r 10) (r 5) (pos + 1 + n)
  have lengths : Text.Mapped btcdRV64NextBase btcdRV64Next
      (setLengths op (r 10) n (cap - (pos + 1))) := mapped_store text (by decide) sized
  rv_block lengths
  have second : btcdRV64NextBase + (302#64 + (0x7c3000 + 0x1aa)) = btcdRV64Barrier := by decide
  have off : readLE op btcdRV64Barrier 4 = 0 := (read_opcode flag m _ _).trans disabled
  rw [second, read_lengths flag, off, ite_eq_left (by decide)]
  rv_block lengths
  have payload : data + word pos + 1 = data + word (pos + 1) := by
    rw [BitVec.add_assoc, word, word, BitVec.ofNat_add]
    rfl
  rw [base, payload]
  apply returnPush _ _ ra sp (r 27)
  · exact mapped_store text (by decide) lengths
  · exact stack
  · rfl
  · exact (read_push slot m (r 5) data (pos + 1) n cap).trans saved
  · exact aligned

/-- For any complete direct push at a live cursor, with sufficient stack
and a disabled write barrier, Next returns true. The new data slice
points to the payload read by Token.read and the cursor skips it. -/
theorem returns_direct (r : Nat → Word) (m : Memory) (data : Word)
    (bytes : List UInt8) (pos cap : Nat) (lt : pos < bytes.length) (bound : bytes.length < 2 ^ 31)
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
    (lo : 1 ≤ bytes[pos].toNat) (small : bytes[pos].toNat ≤ 75)
    (full : bytes[pos].toNat ≤ bytes.length - (pos + 1)) :
    let op := bytes[pos]
    let heap := store64 (advanced r m) (frame (r 2) + 112) (r 10)
    Finishes ⟨btcdRV64NextBase, r, m⟩ (fun t =>
      t.pc = r 1 ∧ t.regs 1 = r 1 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.regs 10 = 1 ∧
      t.mem = pushMemory heap (r 10) (record btcdRV64OpcodesBase op) data (pos + 1) op.toNat cap ∧
      PushResult m t.mem (r 10) data btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase
        btcdRV64Barrier bytes pos cap (pos + 1) op.toNat op) := by
  dsimp only
  apply returns_of_width r m data bytes pos lt (by omega) _ mapped stack code link.1 aligned
    input.view input.live link.2.1 safe text (active_of_index input.view lt bound input.clear)
  intro cur t sp tok thread width
  have first : Text.Mapped btcdRV64NextBase btcdRV64Next (advanced r m) :=
    mapped_store text (by decide) (mapped.afterStore 8 (r 1) code)
  have now : Input (advanced r m) (r 10) data btcdRV64Slot btcdRV64OpcodesBase
      btcdRV64SuccessBase btcdRV64Barrier bytes pos cap := input.advanced link safe flag _ _
  obtain ⟨⟨pc, regs, heap⟩, path, branch⟩ := direct_bounds width lo small lt cap fits limit
    (by rw [tok]; exact now.capacity) first (by rw [sp]; exact extra)
    (by rw [sp, tok]; exact spill.1)
  apply Finishes.prepend path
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
  have run := publishDirect regs mem data pos bytes.length cap bytes[pos].toNat (r 1) (r 2)
    image (receiver.symm ▸ text) (receiver.symm ▸ link.1.flip) ra stack' aligned
    (receiver.symm ▸ flag) ready.disabled table reload lt fits limit full index data' wd space
  obtain ⟨before, after, steps, last, step, retPC, saved, rsp, goroutine, ok, memory⟩ := run
  rw [receiver, ptr] at memory
  refine ⟨before, after, steps, last, step, retPC, saved, rsp, goroutine.trans g, ok, memory, ?_⟩
  rw [memory]
  exact push_result ready safe flag (spill_ordinal spill.1 (advanced_ordinal r m))
    (by omega) bound (read_direct_at small full)

end BtcLean.Impl.ISA.RV64.Next
