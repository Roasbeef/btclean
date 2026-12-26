import BtcLean.Impl.ISA.SerializerAmount
import BtcLean.Impl.ISA.SpentTable
import BtcLean.Impl.ISA.X86.SigHashesAmounts
import BtcLean.Impl.ISA.X86.TreeSteps

/-!
  # btcd's hash of all spent amounts on x86-64

  This module joins the blocks of calcHashInputAmounts with the calls between
  them. The library serves the allocator, binary.Write and Sum256.

  Checked claims:
  * The function writes the SHA-256 hash of the amounts of all spent outputs to
    the result area of its caller.
  * It changes only its result area, its spill slots, the unused stack and free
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
open BtcLean.Script.Sighash.Taproot BtcLean.Serialize

variable {p : Permissions} {lib : Library} {H : GoHeap} {S sp g link tx o n table len : Word}
  {D depth e fee cost most long k : Nat} {I : Word → Prop} {start : Memory} {s : State}
  {outs : List TxOut}

/-- The state at the test of the loop after `k` amounts. -/
def AtAmount (p : Permissions) (H : GoHeap) (sp g : Word) (depth : Nat) (I : Word → Prop)
    (start : Memory) (n table len o link : Word) (outs : List TxOut) (first fee k : Nat)
    (s : State) : Prop :=
  OnAmts p H sp g depth I start o (Runs (amts + 183) sp g) (amtsFields link n table len o)
    (first + k * fee) (encodeElems ((outs.map TxOut.value).take k)).length
    (encodeElems ((outs.map TxOut.value).take k)) s ∧
    s.regs 0 = o ∧ s.regs 2 = word k ∧ s.regs 1 = n

/-- One turn of the loop writes the next amount. -/
theorem amountTurn (at_ : AtAmount p H sp g depth I start n table len o link outs cost fee k s)
    (tools : Tools p lib H I start e fee most)
    (spent : SpentTable (fun x => p.readable x ∧ I x) start table outs long)
    (size : n.toNat = outs.length ∧ len.toNat = outs.length ∧ outs.length < 2 ^ 63)
    (deep : 8 + e ≤ depth) (small : (encodeElems (outs.map TxOut.value)).length ≤ most)
    (room : cost + (k + 1) * fee ≤ H.room start) (lt : k < outs.length) :
    Served p lib (AtAmount p H sp g depth I start n table len o link outs cost fee (k + 1)) s := by
  obtain ⟨h, r0, r2, r1⟩ := at_
  have user := tools.user
  have text := tools.texts (amts, btcdAMD64HashInputAmounts) (by simp [texts])
  have push : 8 ≤ depth := by omega
  have active : k < (outs.map TxOut.value).length := by rwa [List.length_map]
  have row := spent.row k lt
  have item : (outs.map TxOut.value)[k] =
      (TxRead.output start (readLE start (table + word (8 * k)) 8)).value := by
    rw [List.getElem_map, ← row.held]
  have next := elems_next_le active
  have eight : (Codec.encode (outs.map TxOut.value)[k]).length = 8 := rfl
  have wide : (k + 1) * fee = k * fee + fee := Nat.succ_mul k fee
  refine .block (amtsTest user text h push r0 r2 r1 (by omega) (by omega) (by omega)
    (spent.cell lt) rfl (by simpa [word] using row.record.field 0 8 (by decide)) rfl)
    fun t ⟨ht, t0, t3, t1, t7, t6, t8⟩ => ?_
  obtain ⟨ptr, cap, buffer⟩ := ht.seat.buffer
  have frame := ht.seat.locals.frame
  have value : ShaReply.argument t.mem (sp + word 104) 8 =
      Codec.encode (outs.map TxOut.value)[k] := by
    refine SerializerWord.read64 ?_
    rw [ht.know (104, 8, _) (.head _), item]
    rfl
  have const (t : Word × Array (BitVec 8)) (one : t ∈ constants) {m : Memory}
      (f : GoFrame p H ⟨sp, depth, 200⟩ g I start m) := (tools.constants t one).now f
  have short := ht.short
  refine (tools.sums.amount I start ptr cap (encodeElems ((outs.map TxOut.value).take k)) t
    (ht.run.enter frame (tools.texts (_, btcdAMD64BinaryWrite) (by simp [texts])) deep (by decide))
    t0 (const (btcdAMD64WriterITabBase, btcdAMD64WriterITab) (by simp [constants]) frame)
    (by rw [t3]; exact (ht.run.buffer frame deep (by decide) buffer).held) t1
    (const (btcdAMD64LittleEndianITabBase, btcdAMD64LittleEndianITab) (by simp [constants]) frame)
    t7 t6 (const int64Type (by simp [constants]) frame) (by omega) (ht.room (by omega)) ?_
    (by rw [t8]; exact ht.run.slot frame deep (k := 48) (by decide) (by decide)) ?_).run
    fun u ⟨ret, _, reply, effect⟩ => ?_
  · have align := frame.aligned
    rw [t8, BitVec.toNat_add, word, BitVec.toNat_ofNat]
    dsimp only at align
    omega
  · rw [t3, t8]
    intro r one
    exact (((buffer.fresh r one).1).frame frame (off := 104) (l := 8)
      (by change _ ≤ 200; decide)).flip
  rw [t3, t8, value] at reply
  rw [t3] at effect
  have hu := ht.back push buffer ret reply effect (of_decide_eq_true rfl) (by decide) (by decide)
    (Nat.le_refl _)
  refine Served.block (amtsNext user text hu) fun v ⟨hv, v0, v2, v1⟩ => .done ⟨?_, v0, v2, v1⟩
  rwa [elems_step active, List.length_append, wide, ← Nat.add_assoc]

/-- From any turn the loop writes all remaining amounts. -/
theorem amountTurns {k : Nat} {s : State}
    (at_ : AtAmount p H sp g depth I start n table len o link outs cost fee k s)
    (tools : Tools p lib H I start e fee most)
    (spent : SpentTable (fun x => p.readable x ∧ I x) start table outs long)
    (size : n.toNat = outs.length ∧ len.toNat = outs.length ∧ outs.length < 2 ^ 63)
    (deep : 8 + e ≤ depth) (small : (encodeElems (outs.map TxOut.value)).length ≤ most)
    (room : cost + outs.length * fee ≤ H.room start) (le : k ≤ outs.length) :
    Served p lib (AtAmount p H sp g depth I start n table len o link outs cost fee outs.length)
      s := by
  by_cases lt : k < outs.length
  · refine (amountTurn at_ tools spent size deep small ?_ lt).bind fun t again =>
      amountTurns again tools spent size deep small room lt
    have : (k + 1) * fee ≤ _ := Nat.mul_le_mul_right fee lt
    omega
  obtain rfl : k = outs.length := by omega
  exact .done at_
termination_by outs.length - k
decreasing_by omega

/-- The function writes the hash of all amounts to the result area. -/
theorem amountsRun (tools : Tools p lib H I s.mem e fee most) (call : Calls amts link S g s)
    (frame : GoFrame p H ⟨S, D, 64⟩ g I s.mem s.mem) (cached : writerAssert.Cached p H s.mem)
    (deep : 8 + e + 136 ≤ D ∧ 8 ≤ e) (r0 : s.regs 0 = tx) (r3 : s.regs 3 = table)
    (r1 : s.regs 1 = len) (cell : Span (fun x => p.readable x ∧ I x) (tx + 16) 8)
    (count : readLE s.mem (tx + 16) 8 = n)
    (spent : SpentTable (fun x => p.readable x ∧ I x) s.mem table outs long)
    (size : n.toNat = outs.length ∧ len.toNat = outs.length ∧ outs.length < 2 ^ 63)
    (small : (encodeElems (outs.map TxOut.value)).length ≤ most)
    (room : H.charge 40 + outs.length * fee ≤ H.room s.mem) :
    Served p lib (Hashed p H S g link 64 (shaAmounts outs) (H.charge 40 + outs.length * fee) s)
      s := by
  have user := tools.user
  have push : 8 ≤ D - 136 := by omega
  have reach : 8 + e ≤ D - 136 := by omega
  have text := tools.texts (amts, btcdAMD64HashInputAmounts) (by simp [texts])
  have base : GoLocals writerAssert p H ⟨S, D, 64⟩ g I s.mem s.mem [(0, 64)] [] 0 s.mem :=
    ⟨frame, .refl, List.forall_mem_nil _, List.forall_mem_nil _, cached⟩
  refine .block (amtsEnter user text base (by omega) call r0 r3 r1) fun t ⟨ht, t0⟩ => ?_
  refine allocate ht (tools.texts _ (by simp [texts]))
    (tools.constants bufferType (by simp [constants])) tools.makes reach t0 (of_decide_eq_true rfl)
    (by omega) (fun t o t0 aligned own _ zero _ ht => ?_)
  have stage : OnAmts p H (S - word 136) g (D - 136) I s.mem o _ _ _ 0 [] t :=
    ⟨ht.run, ⟨ht.locals, 0, 0, .empty own (aligned (by decide)) zero⟩, Nat.le_refl _⟩
  refine .block (amtsLoad user text stage t0 cell count) fun t ht => ?_
  have at_ : AtAmount p H (S - word 136) g (D - 136) I s.mem n table len o link outs
      (H.charge 40) fee 0 t := by
    unfold AtAmount
    simpa [encodeElems] using ht
  refine (amountTurns at_ tools spent size reach small room (Nat.zero_le _)).bind
    fun t ⟨ht, t0, t2, t1⟩ => ?_
  rw [List.take_of_length_le (List.length_map _).le] at ht
  obtain ⟨ptr, cap, buffer⟩ := ht.seat.buffer
  refine Served.block (amtsMessage user text ht push t0 (by
    rw [t2, ← size.1, word, BitVec.ofNat_toNat, BitVec.setWidth_eq]) t1 buffer)
    fun t ⟨ht, buffer, t0, t3, t1⟩ => ?_
  have frame' := ht.locals.frame
  refine (tools.sha.single I s.mem (encodeElems (outs.map TxOut.value)) t
    (ht.run.enter frame' (tools.texts (_, btcdAMD64Sha256) (by simp [texts])) reach (by decide))
    (small.trans_lt tools.short) t3 (by rw [t1]; exact buffer.holds.fits)
    (by rw [t0]; exact ht.run.source frame' reach (by decide) (contents buffer))
    (by rw [t0, t3]; exact buffer.holds.bytes)).run fun u ⟨back, hash, effect⟩ => ?_
  rw [ht.run.up] at hash
  refine .block (amtsReturn user text (ht.reply push back effect (of_decide_eq_true rfl)
    (by decide) (by decide)) call.canonical) fun w ⟨run, bytes, locals⟩ => .done ⟨?_, ?_, ?_⟩
  · rwa [BitVec.sub_add_cancel] at run
  · rw [BitVec.sub_add_cancel] at bytes
    exact bytes.trans hash
  have done := closed (k := 136) (area := [(0, 64)]) locals frame (by omega)
  simpa [GoLocals.parts, word] using done.effect

end BtcLean.Impl.ISA.X86.SigHashes
