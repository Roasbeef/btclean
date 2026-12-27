import BtcLean.Impl.ISA.RV64.LeafHashRun
import BtcLean.Impl.ISA.RV64.SigHashesPrevOuts
import BtcLean.Impl.ISA.SerializerWord

/-!
  # btcd's hash of all outpoints on RV64

  This module joins the blocks of calcHashPrevOuts with the calls between them.
  The method Write of bytes.Buffer runs two times for each input.

  Checked claims:
  * The function writes the SHA-256 hash of all serialized outpoints to the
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
open BtcLean.Script.Sighash BtcLean.Script.Sighash.Taproot BtcLean.Serialize

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g link tx : Word}
  {D depth e fee most k : Nat} {I : Word → Prop} {start : Memory} {s : State}

/-- The outpoints of all inputs. -/
abbrev points (start : Memory) (tx : Word) : List OutPoint :=
  (TxRead.body start tx).inputs.val.map (·.prevout)

/-- The state at the test of the loop after `k` inputs. -/
def AtPrev (p : Permissions) (H : GoHeap) (sp g : Word) (depth : Nat) (I : Word → Prop)
    (start : Memory) (tx link : Word) (fee k : Nat) (s : State) : Prop :=
  OnPrevs p H sp g depth I start (prevs + 224) (prevsFields link (readLE start (tx + 16) 8))
    (k * (fee + fee)) (encodeElems ((points start tx).take k)).length
    (encodeElems ((points start tx).take k)) s ∧
    s.regs 5 = sp + word 128 ∧ s.regs 6 = readLE start (tx + 8) 8 + word (8 * k) ∧
    s.regs 8 = word k ∧ s.regs 7 = readLE start (tx + 16) 8

/-- One turn of the loop writes the next outpoint. -/
theorem prevTurn (at_ : AtPrev p H sp g depth I start tx link fee k s)
    (tools : Tools p lib H I start e fee most) (whole : Tx p I start tx)
    (live : ∀ x, I x → H.live start x) (deep : e ≤ depth ∧ 40 ≤ e)
    (small : (encodeElems (points start tx)).length ≤ most)
    (room : (k + 1) * (fee + fee) ≤ H.room start) (lt : k < TxRead.count start (tx + 8)) :
    Served p lib (AtPrev p H sp g depth I start tx link fee (k + 1)) s := by
  obtain ⟨h, r5, r6, r8, r7⟩ := at_
  have text := tools.texts (prevs, btcdRV64HashPrevOuts) (by simp [texts])
  have jump := hopAppend (tools.texts _ (by simp [texts]))
  have writes := tools.texts (btcdRV64BufferWriteBase, btcdRV64BufferWrite) (by simp [texts])
  have count : (readLE start (tx + 16) 8).toNat = TxRead.count start (tx + 8) := by
    rw [TxRead.count, BitVec.add_assoc]
    rfl
  have few := whole.inputs
  have active : k < (points start tx).length := by
    rw [List.length_map]
    exact (TxRead.table_length (read := TxRead.input)).symm ▸ lt
  have item : (points start tx)[k] =
      (TxRead.input start (TxRead.entry start (tx + 8) k)).prevout := by
    rw [List.getElem_map]
    exact congrArg TxIn.prevout (TxRead.table_get _)
  have next := elems_next_le active
  have record := whole.spans.input k lt
  have align := whole.lined.input k lt
  have id := record.field 0 32 (by decide)
  rw [show TxRead.entry start (tx + 8) k + word 0 = TxRead.entry start (tx + 8) k from
    BitVec.add_zero _] at id
  have wide : (k + 1) * (fee + fee) = k * (fee + fee) + fee + fee := by
    rw [Nat.succ_mul, Nat.add_assoc]
  have long : (Codec.encode (points start tx)[k]).length = 32 + 4 := by
    rw [item]
    rfl
  refine .block (prevsTest (row := TxRead.entry start (tx + 8) k) text h r5 r6 r8 r7 (by omega)
    (by omega) ⟨(cell whole.spans.ins whole.lined.ins h.seat.locals.frame lt).1,
      fun m f => (cell whole.spans.ins whole.lined.ins f lt).2⟩
    ⟨Nat.mod_one _, by have := id.1; omega, fun i hi => (id.2 i (by omega)).1⟩)
    fun t ⟨ht, t1, t10, t11, t12, t13⟩ => ?_
  have frame := ht.seat.locals.frame
  have parts : Codec.encode (points start tx)[k] =
      (points start tx)[k].txid.bytes ++ Codec.encode (points start tx)[k].vout := rfl
  have hash : (points start tx)[k].txid.bytes =
      ShaReply.argument start (TxRead.entry start (tx + 8) k) 32 := by rw [item]; rfl
  have size : (points start tx)[k].txid.bytes.length = 32 := by rw [hash]; exact List.length_ofFn
  rw [long] at next
  refine ht.write tools.sums jump writes deep.1 t1 (by decide) t10 t11
    (input := (points start tx)[k].txid.bytes) (by rw [t12, size]; rfl)
    (by rw [size, t13]; decide)
    (by
      rw [size]
      exact (Source.input frame (id.mono fun _ h => h.1) (id.mono fun _ h => h.2)).enter frame
        deep.1 (by dsimp only; decide))
    (fun _ _ buffer => by
      rw [size]
      exact buffer.miss frame (by dsimp only; decide) (id.mono fun _ h => h.2)
        (id.mono fun x h => live x h.2))
    (by rw [size, hash]; exact frame.argument (len := 32) (id.mono fun _ h => h.2))
    (of_decide_eq_true rfl) (by omega) (by omega) fun u hu => ?_
  refine Served.block (prevsClear text hu) fun u hu => ?_
  have vout := record.field 32 4 (by decide)
  refine Served.block (prevsIndex text hu ⟨by
      rw [BitVec.toNat_add]
      change (_ + 32) % 2 ^ 64 % 4 = 0
      omega, vout.mono fun _ h => h.1⟩
    fun m f => f.read (vout.mono fun _ h => h.2)) fun t ⟨ht, t1, t10, t11, t12, t13⟩ => ?_
  have frame := ht.seat.locals.frame
  have value : (readLE t.mem (sp + word 68) 4).truncate 32 =
      (points start tx)[k].vout.toBitVec := by
    rw [ht.know (68, 4, _) (.head _), item]
    change _ = (readLE start (TxRead.entry start (tx + 8) k + 32) 4).truncate 32
    simp only [readLE]
    bv_decide
  have four : (Codec.encode (points start tx)[k].vout).length = 4 := rfl
  refine ht.write tools.sums jump writes deep.1 t1 (by decide) t10 t11
    (input := Codec.encode (points start tx)[k].vout) t12 (by rw [t13, four]; decide)
    (by rw [four]; exact .slot frame deep.1 (off := 68) (by decide) (by dsimp only; decide))
    (fun ptr cap buffer r mem => ?_) (SerializerWord.read32 value) (of_decide_eq_true rfl)
    (by omega) (by omega) fun u hu => ?_
  · rw [four]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact frame.clear (off := 68) (l := 128) (n := 40) (k := 4) (.inr (by decide))
        (by dsimp only; decide) (by dsimp only; decide)
    exact (buffer.data.frame frame (off := 68) (l := 4) (by dsimp only; decide)).flip
  refine Served.block (prevsNext text hu) fun v ⟨hv, v5, v6, v8, v7⟩ =>
    .done ⟨?_, v5, v6.trans (nextRow _ _), v8, v7⟩
  rw [elems_step active, parts, ← List.append_assoc, wide, List.length_append, List.length_append]
  exact hv

/-- From any turn the loop writes all remaining outpoints. -/
theorem prevTurns {k : Nat} {s : State}
    (at_ : AtPrev p H sp g depth I start tx link fee k s)
    (tools : Tools p lib H I start e fee most) (whole : Tx p I start tx)
    (live : ∀ x, I x → H.live start x) (deep : e ≤ depth ∧ 40 ≤ e)
    (small : (encodeElems (points start tx)).length ≤ most)
    (room : TxRead.count start (tx + 8) * (fee + fee) ≤ H.room start)
    (le : k ≤ TxRead.count start (tx + 8)) :
    Served p lib (AtPrev p H sp g depth I start tx link fee (TxRead.count start (tx + 8))) s := by
  by_cases lt : k < TxRead.count start (tx + 8)
  · exact (prevTurn at_ tools whole live deep small
      ((Nat.mul_le_mul_right (fee + fee) lt).trans room) lt).bind fun t again =>
      prevTurns again tools whole live deep small room lt
  obtain rfl : k = TxRead.count start (tx + 8) := by omega
  exact .done at_
termination_by TxRead.count start (tx + 8) - k
decreasing_by omega

/-- The heap that the function may take: two calls of Write for each input. -/
def prevsCost (fee n : Nat) : Nat := n * (fee + fee)

/-- The function writes the hash of all outpoints to the result area. -/
theorem prevsRun (tools : Tools p lib H I s.mem e fee most) (pc : s.pc = prevs)
    (frame : GoFrame p H ⟨s.regs 2, D, 48⟩ (s.regs 27) I s.mem s.mem)
    (cached : writerAssert.Cached p H s.mem) (deep : e + 176 ≤ D ∧ 40 ≤ e)
    (even : s.regs 1 &&& ~~~1 = s.regs 1) (arg : s.regs 10 = tx) (whole : Tx p I s.mem tx)
    (small : (encodeElems (points s.mem tx)).length ≤ most)
    (room : prevsCost fee (TxRead.count s.mem (tx + 8)) ≤ H.room s.mem) :
    Served p lib (Hashed p H 40 (shaPrevouts (inputCommitments (TxRead.body s.mem tx)))
      (prevsCost fee (TxRead.count s.mem (tx + 8))) s) s := by
  unfold prevsCost at room ⊢
  have live (x : Word) (h : I x) : H.live s.mem x := (frame.safe x h).live
  have reach : e ≤ D - 176 ∧ 40 ≤ e := by omega
  have text := tools.texts (prevs, btcdRV64HashPrevOuts) (by simp [texts])
  have base : GoLocals writerAssert p H ⟨s.regs 2, D, 48⟩ (s.regs 27) I s.mem s.mem [(8, 40)] [] 0
      s.mem := ⟨frame, .refl, List.forall_mem_nil _, List.forall_mem_nil _, cached⟩
  have count : (readLE s.mem (tx + 16) 8).toNat = TxRead.count s.mem (tx + 8) := by
    rw [TxRead.count, BitVec.add_assoc]
    rfl
  have size : (points s.mem tx).length = TxRead.count s.mem (tx + 8) := by
    rw [List.length_map]
    exact TxRead.table_length (read := TxRead.input)
  refine .block (prevsEnter text base (by omega) pc rfl rfl rfl) fun t ⟨ht, t5, t6, t10⟩ => ?_
  refine .block (ht.wiped (Linked.slice text 40 (by decide +kernel)) t5 t6
    (of_decide_eq_true rfl) (by decide) (by decide)) fun u ⟨hu, same⟩ => ?_
  refine .block (prevsLoad text hu (((same 10 (by decide)).trans t10).trans arg) whole)
    fun t ⟨ht, t5, t6, t8, t7⟩ => ?_
  have at_ : AtPrev p H (s.regs 2 - word 176) (s.regs 27) (D - 176) I s.mem tx (s.regs 1) fee 0
      t := by
    refine ⟨?_, t5, t6.trans (BitVec.add_zero _).symm, t8, t7⟩
    simpa [encodeElems] using ht
  refine (prevTurns at_ tools whole live reach small room (Nat.zero_le _)).bind
    fun t ⟨ht, _, _, t8, t7⟩ => ?_
  rw [← size, List.take_length] at ht
  obtain ⟨ptr, cap, buffer⟩ := ht.seat.buffer
  refine Served.block (prevsMessage text ht (by
    rw [t8, ← count, word, BitVec.ofNat_toNat, BitVec.setWidth_eq]) t7 buffer)
    fun t ⟨ht, buffer, t1, t10, t11, t12⟩ => ?_
  refine digest ht tools reach.1 t1 (by decide) t10 t11 (by rw [t12]; exact buffer.2.fits)
    (by rw [t12]; have := buffer.2.small; omega) small
    (message buffer) buffer.2.bytes (of_decide_eq_true rfl) fun u hash _ hu => ?_
  refine .block (prevsReturn text hu even) fun w ⟨wpc, w2, w27, bytes, locals⟩ =>
    .done ⟨⟨wpc, w2.trans (BitVec.sub_add_cancel _ _), w27⟩, ?_, ?_⟩
  · rw [show s.regs 2 + 8 = s.regs 2 - word 176 + word 184 by
      rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl]
    rw [shaPrevouts, commitments_fst]
    exact bytes.trans hash
  rw [← size]
  have done := (locals.weaken (Nat.le_of_eq (Nat.zero_add _).symm)).higher (k := 176)
    (a := ⟨s.regs 2, D, 48⟩) (area := [(8, 40)]) (l := []) frame (by dsimp only; omega)
  exact done.effect.weaken (by omega)

end BtcLean.Impl.ISA.RV64.SigHashes
