import BtcLean.Impl.ISA.RV64.LeafHashRun
import BtcLean.Impl.ISA.RV64.SigHashesAmounts
import BtcLean.Impl.ISA.SerializerWord
import BtcLean.Impl.ISA.SpentTable

/-!
  # btcd's hash of all spent amounts on RV64

  This module joins the blocks of calcHashInputAmounts with the calls between
  them. The library serves the allocator, binary.Write and Sum256.

  Checked claims:
  * The function writes the SHA-256 hash of the amounts of all spent outputs to
    the result area of its caller.
  * It changes only its result area, its spill slots, the unused stack and free
    heap memory.
-/

namespace BtcLean.Impl.ISA.RV64.SigHashes

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SigHashes
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64.Taproot
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.Sighash.Taproot BtcLean.Serialize

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g link tx o n table len : Word}
  {D depth e fee cost most long k : Nat} {I : Word → Prop} {start : Memory} {s : State}
  {outs : List TxOut}

/-- The state at the test of the loop after `k` amounts. -/
def AtAmount (p : Permissions) (H : GoHeap) (sp g : Word) (depth : Nat) (I : Word → Prop)
    (start : Memory) (n table len o link : Word) (outs : List TxOut) (first fee k : Nat)
    (s : State) : Prop :=
  OnAmts p H sp g depth I start o (amts + 190) (amtsFields link n table len o)
    (first + k * fee) (encodeElems ((outs.map TxOut.value).take k)).length
    (encodeElems ((outs.map TxOut.value).take k)) s ∧
    s.regs 10 = o ∧ s.regs 6 = word k ∧ s.regs 5 = n

/-- One turn of the loop writes the next amount. -/
theorem amountTurn (at_ : AtAmount p H sp g depth I start n table len o link outs cost fee k s)
    (tools : Tools p lib H I start e fee most)
    (spent : SpentTable (fun x => p.readable x ∧ I x) start table outs long)
    (lined : table.toNat % 8 = 0)
    (size : n.toNat = outs.length ∧ len.toNat = outs.length ∧ outs.length < 2 ^ 63)
    (deep : e ≤ depth) (small : (encodeElems (outs.map TxOut.value)).length ≤ most)
    (room : cost + (k + 1) * fee ≤ H.room start) (lt : k < outs.length) :
    Served p lib (AtAmount p H sp g depth I start n table len o link outs cost fee (k + 1)) s := by
  obtain ⟨h, r10, r6, r5⟩ := at_
  have text := tools.texts (amts, btcdRV64HashInputAmounts) (by simp [texts])
  have active : k < (outs.map TxOut.value).length := by rwa [List.length_map]
  have row := spent.row k lt
  have item : (outs.map TxOut.value)[k] =
      (TxRead.output start (readLE start (table + word (8 * k)) 8)).value := by
    rw [List.getElem_map, ← row.held]
  have next := elems_next_le active
  have eight : (Codec.encode (outs.map TxOut.value)[k]).length = 8 := rfl
  have wide : (k + 1) * fee = k * fee + fee := Nat.succ_mul k fee
  have number := row.record.field 0 8 (by decide)
  rw [show readLE start (table + word (8 * k)) 8 + word 0 = _ from BitVec.add_zero _] at number
  refine .block (amtsTest text h r10 r6 r5 (by omega) (by omega) (by omega)
    ⟨(cell spent.cells lined h.seat.locals.frame lt).1, fun m f => (cell spent.cells lined f lt).2⟩
    ⟨⟨row.lined, number.mono fun _ h => h.1⟩, fun m f => f.read (number.mono fun _ h => h.2)⟩)
    fun t ⟨ht, t1, t10, t11, t12, t13, t14, t15⟩ => ?_
  refine ht.hop (hopAmount (tools.texts _ (by simp [texts]))) fun u hu regs um => ?_
  have u1 := (regs 1 (by decide)).trans t1
  have u10 := (regs 10 (by decide)).trans t10
  have u11 := (regs 11 (by decide)).trans t11
  have u12 := (regs 12 (by decide)).trans t12
  have u13 := (regs 13 (by decide)).trans t13
  have u14 := (regs 14 (by decide)).trans t14
  have u15 := (regs 15 (by decide)).trans t15
  obtain ⟨ptr, cap, buffer⟩ := hu.seat.buffer
  have frame := hu.seat.locals.frame
  have value : ShaReply.argument u.mem (sp + word 112) 8 =
      Codec.encode (outs.map TxOut.value)[k] := by
    refine SerializerWord.read64 ?_
    rw [hu.know (112, 8, _) (.head _), item]
    rfl
  have const (t : Word × Array (BitVec 8)) (one : t ∈ constants) {m : Memory}
      (f : GoFrame p H ⟨sp, depth, 200⟩ g I start m) := (tools.constants t one).now f
  have short := hu.short
  refine (tools.writers.amount I start start ptr cap
    (encodeElems ((outs.map TxOut.value).take k)) _ u (fun _ h => h) (fun _ _ => rfl)
    (hu.enter (tools.texts (_, btcdRV64BinaryWrite) (by simp [texts])) deep (by decide) u1
      (by decide))
    u10 (const (btcdRV64WriterITabBase, btcdRV64WriterITab) (by simp [constants]) frame)
    hu.seat.locals.effect.grown
    (by rw [u11, hu.stack]; exact buffer.enter frame deep (by dsimp only; decide)) u12
    (const (btcdRV64LittleEndianITabBase, btcdRV64LittleEndianITab) (by simp [constants]) frame)
    u13 u14 (const int64Type (by simp [constants]) frame) (by omega) (hu.room (by omega)) ?_
    (by rw [u15, hu.stack]
        exact .slot frame deep (off := 112) (by decide) (by dsimp only; decide)) ?_).bind
    fun v ⟨ret, _, reply, effect⟩ => ?_
  · have align := frame.aligned
    rw [u15, BitVec.toNat_add, word, BitVec.toNat_ofNat]
    dsimp only at align
    omega
  · rw [u11, u15]
    intro r one
    exact (((buffer.fresh r one).1).frame frame (off := 112) (l := 8)
      (by dsimp only; decide)).flip
  rw [u11, u15, value] at reply
  rw [u11] at effect
  have hv := hu.back buffer ret u1 reply effect (of_decide_eq_true rfl) (by decide) (by decide)
    (Nat.le_refl _)
  refine Served.block (amtsNext text hv) fun w ⟨hw, w10, w6, w5⟩ => .done ⟨?_, w10, w6, w5⟩
  rwa [elems_step active, List.length_append, wide, ← Nat.add_assoc]

/-- From any turn the loop writes all remaining amounts. -/
theorem amountTurns {k : Nat} {s : State}
    (at_ : AtAmount p H sp g depth I start n table len o link outs cost fee k s)
    (tools : Tools p lib H I start e fee most)
    (spent : SpentTable (fun x => p.readable x ∧ I x) start table outs long)
    (lined : table.toNat % 8 = 0)
    (size : n.toNat = outs.length ∧ len.toNat = outs.length ∧ outs.length < 2 ^ 63)
    (deep : e ≤ depth) (small : (encodeElems (outs.map TxOut.value)).length ≤ most)
    (room : cost + outs.length * fee ≤ H.room start) (le : k ≤ outs.length) :
    Served p lib (AtAmount p H sp g depth I start n table len o link outs cost fee outs.length)
      s := by
  by_cases lt : k < outs.length
  · refine (amountTurn at_ tools spent lined size deep small ?_ lt).bind fun t again =>
      amountTurns again tools spent lined size deep small room lt
    have : (k + 1) * fee ≤ _ := Nat.mul_le_mul_right fee lt
    omega
  obtain rfl : k = outs.length := by omega
  exact .done at_
termination_by outs.length - k
decreasing_by omega

/-- The function writes the hash of all amounts to the result area. -/
theorem amountsRun (tools : Tools p lib H I s.mem e fee most) (pc : s.pc = amts)
    (frame : GoFrame p H ⟨s.regs 2, D, 72⟩ (s.regs 27) I s.mem s.mem)
    (cached : writerAssert.Cached p H s.mem) (deep : e + 128 ≤ D)
    (even : s.regs 1 &&& ~~~1 = s.regs 1) (r10 : s.regs 10 = tx) (r11 : s.regs 11 = table)
    (r12 : s.regs 12 = len) (whole : Tx p I s.mem tx)
    (spent : SpentTable (fun x => p.readable x ∧ I x) s.mem table outs long)
    (lined : table.toNat % 8 = 0)
    (size : (readLE s.mem (tx + 16) 8).toNat = outs.length ∧ len.toNat = outs.length ∧
      outs.length < 2 ^ 63)
    (small : (encodeElems (outs.map TxOut.value)).length ≤ most)
    (room : H.charge 40 + outs.length * fee ≤ H.room s.mem) :
    Served p lib (Hashed p H 64 (shaAmounts outs) (H.charge 40 + outs.length * fee) s) s := by
  have reach : e ≤ D - 128 := by omega
  have text := tools.texts (amts, btcdRV64HashInputAmounts) (by simp [texts])
  have base : GoLocals writerAssert p H ⟨s.regs 2, D, 72⟩ (s.regs 27) I s.mem s.mem [(8, 64)] [] 0
      s.mem := ⟨frame, .refl, List.forall_mem_nil _, List.forall_mem_nil _, cached⟩
  refine .block (amtsEnter text base (by omega) pc rfl rfl rfl r10 r11 r12)
    fun t ⟨ht, t5, t6⟩ => ?_
  refine .block (ht.wiped (text.part 54 (by decide) (by decide) (by decide +kernel)) t5 t6
    (of_decide_eq_true rfl) (by decide) (by decide)) fun u ⟨hu, _⟩ => ?_
  refine .block (amtsAsk text hu) fun t ⟨ht, t1, t10⟩ => ?_
  refine allocate ht (tools.texts _ (by simp [texts])) (tools.texts _ (by simp [texts]))
    (tools.constants bufferType (by simp [constants])) tools.makes reach t1 (by decide) t10
    (of_decide_eq_true rfl) (by omega) (fun t o t10 aligned own _ zero _ ht => ?_)
  have stage : OnAmts p H (s.regs 2 - word 128) (s.regs 27) (D - 128) I s.mem o _ _ _ 0 [] t :=
    ⟨ht.pc, ht.stack, ht.thread, ⟨ht.locals, 0, 0, .empty own (aligned (by decide)) zero⟩,
      Nat.le_refl _⟩
  refine .block (amtsLoad text stage t10
    (whole.field ht.locals.frame 16 (by decide) (by decide)).1
    fun m f => (whole.field f 16 (by decide) (by decide)).2) fun t ⟨ht, t10, t6, t5⟩ => ?_
  have at_ : AtAmount p H (s.regs 2 - word 128) (s.regs 27) (D - 128) I s.mem
      (readLE s.mem (tx + 16) 8) table len o (s.regs 1) outs (0 + H.charge 40) fee 0 t := by
    refine ⟨?_, t10, t6, t5⟩
    simpa [encodeElems] using ht
  refine (amountTurns at_ tools spent lined size reach small (by omega) (Nat.zero_le _)).bind
    fun t ⟨ht, t10, t6, t5⟩ => ?_
  rw [List.take_of_length_le (by rw [List.length_map])] at ht
  obtain ⟨ptr, cap, buffer⟩ := ht.seat.buffer
  refine Served.block (amtsMessage text ht t10 (by
    rw [t6, ← size.1, word, BitVec.ofNat_toNat, BitVec.setWidth_eq]) t5 buffer)
    fun t ⟨ht, buffer, t1, t10, t11, t12⟩ => ?_
  refine digest ht tools reach t1 (by decide) t10 t11 (by rw [t12]; exact buffer.holds.fits) small
    (contents buffer) buffer.holds.bytes (of_decide_eq_true rfl) fun u hash _ hu => ?_
  refine .block (amtsReturn text hu even) fun w ⟨wpc, w2, w27, bytes, locals⟩ =>
    .done ⟨⟨wpc, w2.trans (BitVec.sub_add_cancel _ _), w27⟩, ?_, ?_⟩
  · rw [show s.regs 2 + 8 = s.regs 2 - word 128 + word 136 by
      rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl]
    exact bytes.trans hash
  have done := (locals.weaken (Nat.le_of_eq (Nat.zero_add _).symm)).higher (k := 128)
    (a := ⟨s.regs 2, D, 72⟩) (area := [(8, 64)]) (l := []) frame (by dsimp only; omega)
  exact done.effect.weaken (by omega)

end BtcLean.Impl.ISA.RV64.SigHashes
