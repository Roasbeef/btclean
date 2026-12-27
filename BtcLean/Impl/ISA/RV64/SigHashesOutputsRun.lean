import BtcLean.Impl.ISA.RV64.LeafHashRun
import BtcLean.Impl.ISA.RV64.SigHashesOutputs

/-!
  # btcd's hash of all outputs on RV64

  This module joins the blocks of calcHashOutputs with the calls between them.
  The library serves the allocator and Sum256, and the linked code of WriteTxOut
  writes the outputs.

  Checked claims:
  * The function writes the SHA-256 hash of all serialized outputs to the
    result area of its caller.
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
open BtcLean.Script.Sighash.Taproot BtcLean.Serialize

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g link tx o : Word}
  {D depth e fee cost most k : Nat} {I : Word → Prop} {start : Memory} {s : State}

/-- The state at the test of the loop after `k` outputs. -/
def AtOutput (p : Permissions) (H : GoHeap) (sp g : Word) (depth : Nat) (I : Word → Prop)
    (start : Memory) (tx o link : Word) (first fee k : Nat) (s : State) : Prop :=
  OnOuts p H sp g depth I start o (outs + 150) (outsFields link (readLE start (tx + 40) 8) o)
    (first + k * fee)
    (encodeElems ((TxRead.body start tx).outputs.val.take k)).length
    (encodeElems ((TxRead.body start tx).outputs.val.take k)) s ∧
    s.regs 10 = o ∧ s.regs 7 = word k ∧ s.regs 5 = readLE start (tx + 40) 8 ∧
    s.regs 6 = readLE start (tx + 32) 8 + word (8 * k)

/-- One turn of the loop writes the next output. -/
theorem outputTurn (at_ : AtOutput p H sp g depth I start tx o link cost fee k s)
    (tools : Tools p lib H I start e fee most) (whole : Tx p I start tx)
    (live : ∀ x, I x → H.live start x) (deep : e ≤ depth)
    (small : (encodeElems (TxRead.body start tx).outputs.val).length ≤ most)
    (room : cost + (k + 1) * fee ≤ H.room start) (lt : k < TxRead.count start (tx + 32)) :
    Served p lib (AtOutput p H sp g depth I start tx o link cost fee (k + 1)) s := by
  obtain ⟨h, r10, r7, r5, r6⟩ := at_
  have text := tools.texts (outs, btcdRV64HashOutputs) (by simp [texts])
  have count : (readLE start (tx + 40) 8).toNat = TxRead.count start (tx + 32) := by
    rw [TxRead.count, BitVec.add_assoc]
    rfl
  have few := whole.outputs
  have size : (TxRead.body start tx).outputs.val.length = TxRead.count start (tx + 32) :=
    TxRead.table_length
  have active : k < (TxRead.body start tx).outputs.val.length := size ▸ lt
  have item : (TxRead.body start tx).outputs.val[k] =
      TxRead.output start (TxRead.entry start (tx + 32) k) := TxRead.table_get active
  have next := elems_next_le active
  rw [item] at next
  refine .block (outsTest (row := TxRead.entry start (tx + 32) k) text h r10 r7 r5 r6 (by omega)
    (by omega) ⟨(cell whole.spans.outs whole.lined.outs h.seat.locals.frame lt).1,
      fun m f => (cell whole.spans.outs whole.lined.outs f lt).2⟩)
    fun t ⟨ht, t1, t10, t11, t12, t13, t14⟩ => ?_
  obtain ⟨ptr, cap, buffer⟩ := ht.seat.buffer
  have frame := ht.seat.locals.frame
  have same (x : Word) (h : p.readable x ∧ I x) : t.mem x = start x := frame.same x h.2
  have record := whole.spans.output k lt
  have lock := whole.spans.lock k lt
  have held : TxRead.output t.mem (t.regs 14) = (TxRead.body start tx).outputs.val[k] := by
    rw [t14, item]
    exact TxRead.output_kept same record lock
  have header (off : Nat) (fits : off + 8 ≤ 32) : readLE t.mem (t.regs 14 + word off) 8 =
      readLE start (TxRead.entry start (tx + 32) k + word off) 8 := by
    rw [t14]
    exact TxRead.Spans.keep same (record.field off 8 fits)
  have at8 : readLE t.mem (t.regs 14 + 8) 8 = _ := header 8 (by decide)
  have at24 : readLE t.mem (t.regs 14 + 24) 8 = _ := header 24 (by decide)
  have len : TxRead.count t.mem (t.regs 14 + 8) =
      TxRead.count start (TxRead.entry start (tx + 32) k + 8) := by
    rw [TxRead.count, TxRead.count, BitVec.add_assoc, BitVec.add_assoc]
    exact congrArg BitVec.toNat (header 16 (by decide))
  have source {a : Word} {n : Nat} (span : Span (fun x => p.readable x ∧ I x) a n) :
      Source p H ⟨t.regs 2, e, 40⟩ t.mem a n := by
    rw [ht.stack]
    exact (Source.input frame (span.mono fun _ h => h.1) (span.mono fun _ h => h.2)).enter frame
      deep (by dsimp only; decide)
  have apart {a : Word} {n : Nat} (span : Span (fun x => p.readable x ∧ I x) a n) :
      Clear (GoBuffer.objects o ptr cap) a n := buffer.miss (span.mono fun x h => live x h.2)
  have wide : (k + 1) * fee = k * fee + fee := Nat.succ_mul k fee
  refine (tools.writers.output I start ptr cap
    (encodeElems ((TxRead.body start tx).outputs.val.take k)) t (fun _ h => h) (fun _ _ => rfl)
    (ht.enter (tools.texts (_, btcdRV64WriteTxOut) (by simp [texts])) deep (by decide) t1
      (by decide))
    t10 ((tools.constants (btcdRV64WriterITabBase, btcdRV64WriterITab)
      (by simp [constants])).now frame)
    (by rw [t11, ht.stack]; exact (buffer.enter frame deep (by dsimp only; decide)).held) t12 t13
    (by rw [held, item]; omega)
    (ht.room (by omega)) (by rw [t14]; exact whole.lined.output k lt)
    (by rw [t14]; exact source record)
    (by rw [t11, t14]; exact apart record)
    (by rw [at8, len]; exact source lock)
    (by rw [t11, at8, len]; exact apart lock)
    (by rw [at24, len]; exact whole.full.lock k lt)).bind fun u ⟨ret, _, reply, effect⟩ => ?_
  rw [t11, held] at reply
  rw [t11] at effect
  have hu := ht.back buffer ret t1 reply effect (of_decide_eq_true rfl) (by decide) (by decide)
    (Nat.le_refl _)
  refine Served.block (outsNext text hu)
    fun v ⟨hv, v10, v7, v5, v6⟩ => .done ⟨?_, v10, v7, v5, v6.trans (nextRow _ _)⟩
  rwa [elems_step active, List.length_append, wide, ← Nat.add_assoc]

/-- From any turn the loop writes all remaining outputs. -/
theorem outputTurns {k : Nat} {s : State}
    (at_ : AtOutput p H sp g depth I start tx o link cost fee k s)
    (tools : Tools p lib H I start e fee most) (whole : Tx p I start tx)
    (live : ∀ x, I x → H.live start x) (deep : e ≤ depth)
    (small : (encodeElems (TxRead.body start tx).outputs.val).length ≤ most)
    (room : cost + TxRead.count start (tx + 32) * fee ≤ H.room start)
    (le : k ≤ TxRead.count start (tx + 32)) :
    Served p lib (AtOutput p H sp g depth I start tx o link cost fee
      (TxRead.count start (tx + 32))) s := by
  by_cases lt : k < TxRead.count start (tx + 32)
  · refine (outputTurn at_ tools whole live deep small ?_ lt).bind fun t again =>
      outputTurns again tools whole live deep small room lt
    have : (k + 1) * fee ≤ _ := Nat.mul_le_mul_right fee lt
    omega
  obtain rfl : k = TxRead.count start (tx + 32) := by omega
  exact .done at_
termination_by TxRead.count start (tx + 32) - k
decreasing_by omega

/-- The heap that the function may take: its buffer and one call for each
output. -/
def outputsCost (H : GoHeap) (fee n : Nat) : Nat := H.charge 40 + n * fee

/-- The function writes the hash of all outputs to the result area. -/
theorem outputsRun (tools : Tools p lib H I s.mem e fee most) (pc : s.pc = outs)
    (frame : GoFrame p H ⟨s.regs 2, D, 48⟩ (s.regs 27) I s.mem s.mem)
    (cached : writerAssert.Cached p H s.mem) (deep : e + 128 ≤ D)
    (even : s.regs 1 &&& ~~~1 = s.regs 1) (arg : s.regs 10 = tx) (whole : Tx p I s.mem tx)
    (small : (encodeElems (TxRead.body s.mem tx).outputs.val).length ≤ most)
    (room : outputsCost H fee (TxRead.count s.mem (tx + 32)) ≤ H.room s.mem) :
    Served p lib (Hashed p H 40 (shaOutputs (TxRead.body s.mem tx).outputs.val)
      (outputsCost H fee (TxRead.count s.mem (tx + 32))) s) s := by
  unfold outputsCost at room ⊢
  have live (x : Word) (h : I x) : H.live s.mem x := (frame.safe x h).live
  have reach : e ≤ D - 128 := by omega
  have text := tools.texts (outs, btcdRV64HashOutputs) (by simp [texts])
  have base : GoLocals writerAssert p H ⟨s.regs 2, D, 48⟩ (s.regs 27) I s.mem s.mem [(8, 40)] [] 0
      s.mem := ⟨frame, .refl, List.forall_mem_nil _, List.forall_mem_nil _, cached⟩
  have count : (readLE s.mem (tx + 40) 8).toNat = TxRead.count s.mem (tx + 32) := by
    rw [TxRead.count, BitVec.add_assoc]
    rfl
  have size : (TxRead.body s.mem tx).outputs.val.length = TxRead.count s.mem (tx + 32) :=
    TxRead.table_length
  refine .block (outsEnter text base (by omega) pc rfl rfl rfl arg) fun t ⟨ht, t5, t6⟩ => ?_
  refine .block (ht.wiped (Linked.slice text 38 (by decide +kernel)) t5 t6
    (of_decide_eq_true rfl) (by decide) (by decide)) fun u ⟨hu, _⟩ => ?_
  refine .block (outsAsk text hu) fun t ⟨ht, t1, t10⟩ => ?_
  refine allocate ht (tools.texts _ (by simp [texts])) (tools.texts _ (by simp [texts]))
    (tools.constants bufferType (by simp [constants])) tools.makes reach t1 (by decide) t10
    (of_decide_eq_true rfl) (by omega) (fun t o t10 aligned own _ zero _ ht => ?_)
  have stage : OnOuts p H (s.regs 2 - word 128) (s.regs 27) (D - 128) I s.mem o _ _ _ 0 [] t :=
    ⟨ht.pc, ht.stack, ht.thread, ⟨ht.locals, 0, 0, .empty own (aligned (by decide)) zero⟩,
      Nat.le_refl _⟩
  refine .block (outsLoad text stage t10 whole) fun t ⟨ht, t10, t7, t5, t6⟩ => ?_
  have at_ : AtOutput p H (s.regs 2 - word 128) (s.regs 27) (D - 128) I s.mem tx o (s.regs 1)
      (0 + H.charge 40) fee 0 t := by
    refine ⟨?_, t10, t7, t5, t6.trans (BitVec.add_zero _).symm⟩
    simpa [encodeElems] using ht
  refine (outputTurns at_ tools whole live reach small (by omega) (Nat.zero_le _)).bind
    fun t ⟨ht, t10, t7, t5, _⟩ => ?_
  rw [← size, List.take_length] at ht
  obtain ⟨ptr, cap, buffer⟩ := ht.seat.buffer
  refine Served.block (outsMessage text ht t10 (by
    rw [t7, ← count, word, BitVec.ofNat_toNat, BitVec.setWidth_eq]) t5 buffer)
    fun t ⟨ht, buffer, t1, t10, t11, t12⟩ => ?_
  refine digest ht tools reach t1 (by decide) t10 t11 (by rw [t12]; exact buffer.holds.fits)
    (by rw [t12]; have := buffer.holds.small; omega) small
    (contents buffer) buffer.holds.bytes (of_decide_eq_true rfl) fun u hash _ hu => ?_
  refine .block (outsReturn text hu even) fun w ⟨wpc, w2, w27, bytes, locals⟩ =>
    .done ⟨⟨wpc, w2.trans (BitVec.sub_add_cancel _ _), w27⟩, ?_, ?_⟩
  · rw [show s.regs 2 + 8 = s.regs 2 - word 128 + word 136 by
      rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl]
    exact bytes.trans hash
  rw [← size]
  have done := (locals.weaken (Nat.le_of_eq (Nat.zero_add _).symm)).higher (k := 128)
    (a := ⟨s.regs 2, D, 48⟩) (area := [(8, 40)]) (l := []) frame (by dsimp only; omega)
  exact done.effect.weaken (by omega)

end BtcLean.Impl.ISA.RV64.SigHashes
