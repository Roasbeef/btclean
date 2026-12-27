import BtcLean.Impl.ISA.SerializerWord
import BtcLean.Impl.ISA.X86.SigHashesSequence
import BtcLean.Impl.ISA.X86.TreeSteps
import BtcLean.Impl.ISA.X86.WireTx

/-!
  # btcd's hash of all outnumbers on x86-64

  This module joins the blocks of calcHashSequence with the calls between them.
  The method Write of bytes.Buffer runs one time for each input.

  Checked claims:
  * The function writes the SHA-256 hash of all serialized outnumbers to the
    result area of its caller.
  * It changes only its result area, its spill slot, the unused stack and free
    heap memory.
-/

namespace BtcLean.Impl.ISA.X86.SigHashes

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SigHashes
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Taproot
open BtcLean.Script.Sighash BtcLean.Script.Sighash.Taproot BtcLean.Serialize

variable {p : Permissions} {lib : Library} {H : GoHeap} {S sp g link tx : Word}
  {D depth e fee most k : Nat} {I : Word → Prop} {start : Memory} {s : State}
  {post : State → Prop}

/-- The outnumbers of all inputs. -/
abbrev numbers (start : Memory) (tx : Word) : List UInt32 :=
  (TxRead.body start tx).inputs.val.map (·.sequence)

/-- The state at the test of the loop after `k` inputs. -/
def AtSeq (p : Permissions) (H : GoHeap) (sp g : Word) (depth : Nat) (I : Word → Prop)
    (start : Memory) (tx link : Word) (fee k : Nat) (s : State) : Prop :=
  OnSeqs p H sp g depth I start (Runs (seqs + 160) sp g)
    (seqsFields link (readLE start (tx + 16) 8) (readLE start (tx + 8) 8)) (k * fee)
    (encodeElems ((numbers start tx).take k)).length (encodeElems ((numbers start tx).take k)) s ∧
    s.regs 0 = word k ∧ s.regs 2 = sp + word 112 ∧ s.regs 6 = readLE start (tx + 8) 8 ∧
    s.regs 8 = readLE start (tx + 16) 8

/-- One turn of the loop writes the next sequence number. -/
theorem seqTurn (at_ : AtSeq p H sp g depth I start tx link fee k s)
    (tools : Tools p lib H I start e fee most) (whole : Wire.Tx p I start tx)
    (deep : 8 + e ≤ depth)
    (small : (encodeElems (numbers start tx)).length ≤ most)
    (room : (k + 1) * fee ≤ H.room start) (lt : k < TxRead.count start (tx + 8)) :
    Served p lib (AtSeq p H sp g depth I start tx link fee (k + 1)) s := by
  obtain ⟨h, r0, r2, r6, r8⟩ := at_
  have user := tools.user
  have text := tools.texts (seqs, btcdAMD64HashSequence) (by simp [texts])
  have writes := tools.texts (btcdAMD64BufferWriteBase, btcdAMD64BufferWrite) (by simp [texts])
  have push : 8 ≤ depth := by omega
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
  have wide : (k + 1) * fee = k * fee + fee := Nat.succ_mul k fee
  have four : (Codec.encode (numbers start tx)[k]).length = 4 := rfl
  refine .block (seqsTest user text h push r0 r2 r6 r8 (by omega) (by omega)
    (whole.spans.ins.field (8 * k) 8 (by omega)) rfl (record.field 88 4 (by decide)) rfl)
    fun t ⟨ht, t0, t3, t1, t7⟩ => ?_
  have frame := ht.seat.locals.frame
  have value : (readLE t.mem (sp + word 60) 4).truncate 32 = (numbers start tx)[k].toBitVec := by
    rw [ht.know (60, 4, _) (.head _), item]
    rfl
  refine ht.write tools.sums writes deep t0 t3 (input := Codec.encode (numbers start tx)[k])
    t1 (by rw [t7, four]; decide) (ht.run.slot frame deep (k := 32) (by decide)
      (by rw [four]; decide))
    (fun ptr cap buffer r mem => ?_) (SerializerWord.read32 value) (of_decide_eq_true rfl)
    (by omega) (by omega) fun u hu => ?_
  · rw [four]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact frame.clear (off := 60) (l := 112) (n := 40) (k := 4) (.inr (by decide))
        (by change _ ≤ 216; decide) (by change _ ≤ 216; decide)
    exact (buffer.data.frame frame (off := 60) (l := 4) (by change _ ≤ 216; decide)).flip
  refine Served.block (seqsNext user text hu) fun v hv => .done ?_
  unfold AtSeq
  rw [elems_step active, wide, List.length_append]
  exact hv

/-- From any turn the loop writes all remaining outnumbers. -/
theorem seqTurns {k : Nat} {s : State}
    (at_ : AtSeq p H sp g depth I start tx link fee k s)
    (tools : Tools p lib H I start e fee most) (whole : Wire.Tx p I start tx)
    (deep : 8 + e ≤ depth)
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

/-- The function writes the hash of all outnumbers to the result area. -/
theorem seqsRun (tools : Tools p lib H I s.mem e fee most) (call : Calls seqs link S g s)
    (frame : GoFrame p H ⟨S, D, 40⟩ g I s.mem s.mem) (cached : writerAssert.Cached p H s.mem)
    (deep : 8 + e + 176 ≤ D ∧ 48 ≤ e) (arg : s.regs 0 = tx) (whole : Wire.Tx p I s.mem tx)
    (small : (encodeElems (numbers s.mem tx)).length ≤ most)
    (room : seqsCost fee (TxRead.count s.mem (tx + 8)) ≤ H.room s.mem) :
    Served p lib (Hashed p H S g link 40
      (shaSequences (inputCommitments (TxRead.body s.mem tx)))
      (seqsCost fee (TxRead.count s.mem (tx + 8))) s) s := by
  unfold seqsCost at room ⊢
  have user := tools.user
  have push : 8 ≤ D - 176 := by omega
  have reach : 8 + e ≤ D - 176 := by omega
  have text := tools.texts (seqs, btcdAMD64HashSequence) (by simp [texts])
  have base : GoLocals writerAssert p H ⟨S, D, 40⟩ g I s.mem s.mem [(0, 40)] [] 0 s.mem :=
    ⟨frame, .refl, List.forall_mem_nil _, List.forall_mem_nil _, cached⟩
  have count : (readLE s.mem (tx + 16) 8).toNat = TxRead.count s.mem (tx + 8) := by
    rw [TxRead.count, BitVec.add_assoc]
    rfl
  have size : (numbers s.mem tx).length = TxRead.count s.mem (tx + 8) := by
    rw [List.length_map]
    exact TxRead.table_length (read := TxRead.input)
  refine .block (seqsEnter user text base (by omega) call arg
    (whole.spans.header.field 8 16 (by decide)) rfl rfl) fun t ht => ?_
  have at_ : AtSeq p H (S - word 176) g (D - 176) I s.mem tx link fee 0 t := by
    unfold AtSeq
    simpa [encodeElems] using ht
  refine (seqTurns at_ tools whole reach small room (Nat.zero_le _)).bind
    fun t ⟨ht, t0, _, _, t8⟩ => ?_
  rw [← size, List.take_length] at ht
  obtain ⟨ptr, cap, buffer⟩ := ht.seat.buffer
  refine Served.block (seqsMessage user text ht push (by
    rw [t0, ← count, word, BitVec.ofNat_toNat, BitVec.setWidth_eq]) t8 buffer)
    fun t ⟨ht, buffer, t0, t3, t1⟩ => ?_
  have frame' := ht.locals.frame
  refine (tools.sha.single I s.mem (encodeElems (numbers s.mem tx)) t
    (ht.run.enter frame' (tools.texts (_, btcdAMD64Sha256) (by simp [texts])) reach (by decide))
    (small.trans_lt tools.short) t3 (by rw [t1]; exact user.legal buffer.data.read buffer.2.fits)
    (by rw [t0]; exact ht.run.source frame' reach (by decide) (message buffer))
    (by rw [t0, t3]; exact buffer.2.bytes)).run fun u ⟨back, hash, effect⟩ => ?_
  rw [ht.run.up] at hash
  refine .block (seqsReturn user text (ht.reply push back effect (of_decide_eq_true rfl)
    (by decide) (by decide)) call.canonical) fun w ⟨run, bytes, locals⟩ => .done ⟨?_, ?_, ?_⟩
  · rwa [BitVec.sub_add_cancel] at run
  · rw [BitVec.sub_add_cancel] at bytes
    rw [shaSequences, commitments_snd]
    exact bytes.trans hash
  have done := closed (k := 176) (area := [(0, 40)]) locals frame (by omega)
  rw [← size]
  simpa [GoLocals.parts, word] using done.effect

end BtcLean.Impl.ISA.X86.SigHashes
