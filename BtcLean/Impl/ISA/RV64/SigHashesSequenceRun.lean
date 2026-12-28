import BtcLean.Impl.ISA.RV64.LeafHashRun
import BtcLean.Impl.ISA.RV64.SigHashesSequence
import BtcLean.Impl.ISA.SerializerWord

/-!
  # btcd's hash of all sequence numbers on RV64

  This module joins the blocks of calcHashSequence with the calls between them.
  The method Write of bytes.Buffer runs one time for each input.

  Checked claims:
  * The function writes the SHA-256 hash of all serialized sequence numbers to
    the result area of its caller.
  * It changes only its result area, its spill slot, the unused stack and free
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
open BtcLean.Script.Sighash BtcLean.Script.Sighash.Taproot BtcLean.Serialize

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g link tx : Word}
  {D depth e fee most k : Nat} {I : Word → Prop} {start : Memory} {s : State}

/-- The sequence numbers of all inputs. -/
abbrev numbers (start : Memory) (tx : Word) : List UInt32 :=
  (TxRead.body start tx).inputs.val.map (·.sequence)

/-- The state at the test of the loop after `k` inputs. -/
def AtSeq (p : Permissions) (H : GoHeap) (sp g : Word) (depth : Nat) (I : Word → Prop)
    (start : Memory) (tx link : Word) (fee k : Nat) (s : State) : Prop :=
  OnSeqs p H sp g depth I start (seqs + 206) (seqsFields link (readLE start (tx + 16) 8))
    (k * fee) (encodeElems ((numbers start tx).take k)).length
    (encodeElems ((numbers start tx).take k)) s ∧
    s.regs 5 = sp + word 120 ∧ s.regs 6 = readLE start (tx + 8) 8 + word (8 * k) ∧
    s.regs 8 = word k ∧ s.regs 7 = readLE start (tx + 16) 8

/-- One turn of the loop writes the next sequence number. -/
theorem seqTurn (at_ : AtSeq p H sp g depth I start tx link fee k s)
    (tools : Tools p lib H I start e fee most) (whole : Tx p I start tx)
    (deep : e ≤ depth)
    (small : (encodeElems (numbers start tx)).length ≤ most)
    (room : (k + 1) * fee ≤ H.room start) (lt : k < TxRead.count start (tx + 8)) :
    Served p lib (AtSeq p H sp g depth I start tx link fee (k + 1)) s := by
  obtain ⟨h, r5, r6, r8, r7⟩ := at_
  have text := tools.texts (seqs, btcdRV64HashSequence) (by simp [texts])
  have jump := hopAppend (tools.texts _ (by simp [texts]))
  have writes := tools.texts (btcdRV64BufferWriteBase, btcdRV64BufferWrite) (by simp [texts])
  have count : (readLE start (tx + 16) 8).toNat = TxRead.count start (tx + 8) := by
    rw [TxRead.count, BitVec.add_assoc]
    rfl
  have few := whole.inputs
  have active : k < (numbers start tx).length := by
    rw [List.length_map]
    exact (TxRead.table_length (read := TxRead.input)).symm ▸ lt
  have item : (numbers start tx)[k] =
      (TxRead.input start (TxRead.entry start (tx + 8) k)).sequence := by
    rw [List.getElem_map]
    exact congrArg TxIn.sequence (TxRead.table_get _)
  have next := elems_next_le active
  have record := whole.spans.input k lt
  have align := whole.lined.input k lt
  have wide : (k + 1) * fee = k * fee + fee := Nat.succ_mul k fee
  have four : (Codec.encode (numbers start tx)[k]).length = 4 := rfl
  have number := record.field 88 4 (by decide)
  refine .block (seqsTest (row := TxRead.entry start (tx + 8) k) text h r5 r6 r8 r7 (by omega)
    (by omega) ⟨(cell whole.spans.ins whole.lined.ins h.seat.locals.frame lt).1,
      fun m f => (cell whole.spans.ins whole.lined.ins f lt).2⟩) fun t ⟨ht, t5, t6⟩ => ?_
  refine .block (seqsNumber text ht t5 t6 ⟨by
      have := number.1
      rw [BitVec.toNat_add]
      change (_ + 88) % 2 ^ 64 % 4 = 0
      omega, number.mono fun _ h => h.1⟩
    fun m f => f.read (number.mono fun _ h => h.2)) fun t ⟨ht, t1, t10, t11, t12, t13⟩ => ?_
  have frame := ht.seat.locals.frame
  have value : (readLE t.mem (sp + word 68) 4).truncate 32 = (numbers start tx)[k].toBitVec := by
    rw [ht.know (68, 4, _) (.head _), item]
    change _ = (readLE start (TxRead.entry start (tx + 8) k + 88) 4).truncate 32
    simp only [readLE]
    bv_decide
  refine ht.write tools.sums jump writes deep t1 (by decide) t10 t11
    (input := Codec.encode (numbers start tx)[k]) t12 (by rw [t13, four]; decide)
    (by rw [four]; exact .slot frame deep (off := 68) (by decide) (by dsimp only; decide))
    (fun ptr cap buffer r mem => ?_) (SerializerWord.read32 value) (of_decide_eq_true rfl)
    (by omega) (by omega) fun u hu => ?_
  · rw [four]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact frame.clear (off := 68) (l := 120) (n := 40) (k := 4) (.inr (by decide))
        (by dsimp only; decide) (by dsimp only; decide)
    exact (buffer.data.frame frame (off := 68) (l := 4) (by dsimp only; decide)).flip
  refine Served.block (seqsNext text hu) fun v ⟨hv, v5, v6, v8, v7⟩ =>
    .done ⟨?_, v5, v6.trans (nextRow _ _), v8, v7⟩
  rw [elems_step active, wide, List.length_append]
  exact hv

/-- From any turn the loop writes all remaining sequence numbers. -/
theorem seqTurns {k : Nat} {s : State}
    (at_ : AtSeq p H sp g depth I start tx link fee k s)
    (tools : Tools p lib H I start e fee most) (whole : Tx p I start tx)
    (deep : e ≤ depth)
    (small : (encodeElems (numbers start tx)).length ≤ most)
    (room : TxRead.count start (tx + 8) * fee ≤ H.room start)
    (le : k ≤ TxRead.count start (tx + 8)) :
    Served p lib (AtSeq p H sp g depth I start tx link fee (TxRead.count start (tx + 8))) s := by
  by_cases lt : k < TxRead.count start (tx + 8)
  · exact (seqTurn at_ tools whole deep small
      ((Nat.mul_le_mul_right fee lt).trans room) lt).bind fun t again =>
      seqTurns again tools whole deep small room lt
  obtain rfl : k = TxRead.count start (tx + 8) := by omega
  exact .done at_
termination_by TxRead.count start (tx + 8) - k
decreasing_by omega

/-- The heap that the function may take: one call of Write for each input. -/
def seqsCost (fee n : Nat) : Nat := n * fee

/-- The function writes the hash of all sequence numbers to the result area. -/
theorem seqsRun (tools : Tools p lib H I s.mem e fee most) (pc : s.pc = seqs)
    (frame : GoFrame p H ⟨s.regs 2, D, 48⟩ (s.regs 27) I s.mem s.mem)
    (cached : writerAssert.Cached p H s.mem) (deep : e + 168 ≤ D)
    (even : s.regs 1 &&& ~~~1 = s.regs 1) (arg : s.regs 10 = tx) (whole : Tx p I s.mem tx)
    (small : (encodeElems (numbers s.mem tx)).length ≤ most)
    (room : seqsCost fee (TxRead.count s.mem (tx + 8)) ≤ H.room s.mem) :
    Served p lib (Hashed p H 40 (shaSequences (inputCommitments (TxRead.body s.mem tx)))
      (seqsCost fee (TxRead.count s.mem (tx + 8))) s) s := by
  unfold seqsCost at room ⊢
  have reach : e ≤ D - 168 := by omega
  have text := tools.texts (seqs, btcdRV64HashSequence) (by simp [texts])
  have base : GoLocals writerAssert p H ⟨s.regs 2, D, 48⟩ (s.regs 27) I s.mem s.mem [(8, 40)] [] 0
      s.mem := ⟨frame, .refl, List.forall_mem_nil _, List.forall_mem_nil _, cached⟩
  have count : (readLE s.mem (tx + 16) 8).toNat = TxRead.count s.mem (tx + 8) := by
    rw [TxRead.count, BitVec.add_assoc]
    rfl
  have size : (numbers s.mem tx).length = TxRead.count s.mem (tx + 8) := by
    rw [List.length_map]
    exact TxRead.table_length (read := TxRead.input)
  refine .block (seqsEnter text base (by omega) pc rfl rfl rfl) fun t ⟨ht, t5, t6, t10⟩ => ?_
  refine .block (ht.wiped (Linked.slice text 42 (by decide +kernel)) t5 t6
    (of_decide_eq_true rfl) (by decide) (by decide)) fun u ⟨hu, same⟩ => ?_
  refine .block (seqsLoad text hu (((same 10 (by decide)).trans t10).trans arg) whole)
    fun t ⟨ht, t5, t6, t8, t7⟩ => ?_
  have at_ : AtSeq p H (s.regs 2 - word 168) (s.regs 27) (D - 168) I s.mem tx (s.regs 1) fee 0
      t := by
    refine ⟨?_, t5, t6.trans (BitVec.add_zero _).symm, t8, t7⟩
    simpa [encodeElems] using ht
  refine (seqTurns at_ tools whole reach small room (Nat.zero_le _)).bind
    fun t ⟨ht, _, _, t8, t7⟩ => ?_
  rw [← size, List.take_length] at ht
  obtain ⟨ptr, cap, buffer⟩ := ht.seat.buffer
  refine Served.block (seqsMessage text ht (by
    rw [t8, ← count, word, BitVec.ofNat_toNat, BitVec.setWidth_eq]) t7 buffer)
    fun t ⟨ht, buffer, t1, t10, t11, t12⟩ => ?_
  refine digest ht tools reach t1 (by decide) t10 t11 (by rw [t12]; exact buffer.2.fits)
    (by rw [t12]; have := buffer.2.small; omega) small
    (message buffer) buffer.2.bytes (of_decide_eq_true rfl) fun u hash _ hu => ?_
  refine .block (seqsReturn text hu even) fun w ⟨wpc, w2, w27, bytes, locals⟩ =>
    .done ⟨⟨wpc, w2.trans (BitVec.sub_add_cancel _ _), w27⟩, ?_, ?_⟩
  · rw [show s.regs 2 + 8 = s.regs 2 - word 168 + word 176 by
      rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl]
    rw [shaSequences, commitments_snd]
    exact bytes.trans hash
  rw [← size]
  have done := (locals.weaken (Nat.le_of_eq (Nat.zero_add _).symm)).higher (k := 168)
    (a := ⟨s.regs 2, D, 48⟩) (area := [(8, 40)]) (l := []) frame (by dsimp only; omega)
  exact done.effect.weaken (by omega)

end BtcLean.Impl.ISA.RV64.SigHashes
