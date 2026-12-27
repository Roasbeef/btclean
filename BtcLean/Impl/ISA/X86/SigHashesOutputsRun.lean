import BtcLean.Impl.ISA.X86.SigHashesOutputs
import BtcLean.Impl.ISA.X86.TreeSteps
import BtcLean.Impl.ISA.X86.WireTx

/-!
  # btcd's hash of all outputs on x86-64

  This module joins the blocks of calcHashOutputs with the calls between them.
  The library serves the allocator and Sum256, and the linked code of WriteTxOut
  writes the outputs.

  Checked claims:
  * The function writes the SHA-256 hash of all serialized outputs to the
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
open BtcLean.Script.Sighash.Taproot BtcLean.Serialize

variable {p : Permissions} {lib : Library} {H : GoHeap} {S sp g link tx o : Word}
  {D depth e fee cost most k : Nat} {I : Word → Prop} {start : Memory} {s : State}
  {post : State → Prop}

/-- The state at the test of the loop after `k` outputs. -/
def AtOutput (p : Permissions) (H : GoHeap) (sp g : Word) (depth : Nat) (I : Word → Prop)
    (start : Memory) (tx o link : Word) (first fee k : Nat) (s : State) : Prop :=
  OnOuts p H sp g depth I start o (Runs (outs + 141) sp g)
    (outsFields link (readLE start (tx + 40) 8) (readLE start (tx + 32) 8) o)
    (first + k * fee)
    (encodeElems ((TxRead.body start tx).outputs.val.take k)).length
    (encodeElems ((TxRead.body start tx).outputs.val.take k)) s ∧
    s.regs 0 = o ∧ s.regs 3 = word k ∧ s.regs 1 = readLE start (tx + 40) 8 ∧
    s.regs 2 = readLE start (tx + 32) 8

/-- One turn of the loop writes the next output. -/
theorem outputTurn (at_ : AtOutput p H sp g depth I start tx o link cost fee k s)
    (tools : Tools p lib H I start e fee most) (whole : Wire.Tx p I start tx)
    (lined : TxRead.Aligned start tx) (live : ∀ x, I x → H.live start x) (deep : 8 + e ≤ depth)
    (small : (encodeElems (TxRead.body start tx).outputs.val).length ≤ most)
    (room : cost + (k + 1) * fee ≤ H.room start) (lt : k < TxRead.count start (tx + 32)) :
    Served p lib (AtOutput p H sp g depth I start tx o link cost fee (k + 1)) s := by
  obtain ⟨h, r0, r3, r1, r2⟩ := at_
  have user := tools.user
  have text := tools.texts (outs, btcdAMD64HashOutputs) (by simp [texts])
  have push : 8 ≤ depth := by omega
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
  refine .block (outsTest user text h push r0 r3 r1 r2 (by omega) (by omega)
    (whole.spans.outs.field (8 * k) 8 (by omega))) fun t ⟨ht, t0, t3, t1, t7, t6⟩ => ?_
  obtain ⟨ptr, cap, buffer⟩ := ht.seat.buffer
  have frame := ht.seat.locals.frame
  have same (x : Word) (h : p.readable x ∧ I x) : t.mem x = start x := frame.same x h.2
  have record := whole.spans.output k lt
  have lock := whole.spans.lock k lt
  have held : TxRead.output t.mem (t.regs 6) = (TxRead.body start tx).outputs.val[k] := by
    rw [t6, item]
    exact TxRead.output_kept same record lock
  have header (off : Nat) (fits : off + 8 ≤ 32) : readLE t.mem (t.regs 6 + word off) 8 =
      readLE start (TxRead.entry start (tx + 32) k + word off) 8 := by
    rw [t6]
    exact TxRead.Spans.keep same (record.field off 8 fits)
  have at8 : readLE t.mem (t.regs 6 + 8) 8 = _ := header 8 (by decide)
  have at24 : readLE t.mem (t.regs 6 + 24) 8 = _ := header 24 (by decide)
  have len : TxRead.count t.mem (t.regs 6 + 8) =
      TxRead.count start (TxRead.entry start (tx + 32) k + 8) := by
    rw [TxRead.count, TxRead.count, BitVec.add_assoc, BitVec.add_assoc]
    exact congrArg BitVec.toNat (header 16 (by decide))
  have source {a : Word} {n : Nat} (span : Span (fun x => p.readable x ∧ I x) a n) :
      Source p H ⟨sp, depth, 176⟩ t.mem a n :=
    .input frame (span.mono fun _ h => h.1) (span.mono fun _ h => h.2)
  have apart {a : Word} {n : Nat} (span : Span (fun x => p.readable x ∧ I x) a n) :
      Clear (GoBuffer.objects o ptr cap) a n := buffer.miss (span.mono fun x h => live x h.2)
  have wide : (k + 1) * fee = k * fee + fee := Nat.succ_mul k fee
  refine (tools.writers.output I start ptr cap
    (encodeElems ((TxRead.body start tx).outputs.val.take k)) t (fun _ h => h) (fun _ _ => rfl)
    (ht.run.enter frame (tools.texts (_, btcdAMD64WriteTxOut) (by simp [texts])) deep (by decide))
    t0 ((tools.constants (btcdAMD64WriterITabBase, btcdAMD64WriterITab)
      (by simp [constants])).now frame)
    (by rw [t3]; exact (ht.run.buffer frame deep (by decide) buffer).held) t1 t7
    (by rw [held, item]; omega)
    (ht.room (by omega)) (by rw [t6]; exact lined.output k lt)
    (by rw [t6]; exact ht.run.source frame deep (by decide) (source record))
    (by rw [t3, t6]; exact apart record)
    (by rw [at8, len]; exact ht.run.source frame deep (by decide) (source lock))
    (by rw [t3, at8, len]; exact apart lock)
    (by rw [at24, len]; exact whole.full.lock k lt)).bind fun u ⟨ret, _, reply, effect⟩ => ?_
  rw [t3, held] at reply
  rw [t3] at effect
  have hu := ht.back push buffer ret reply effect (of_decide_eq_true rfl) (by decide) (by decide)
    (Nat.le_refl _)
  refine Served.block (outsNext user text hu)
    fun v ⟨hv, v0, v3, v1, v2⟩ => .done ⟨?_, v0, v3, v1, v2⟩
  rwa [elems_step active, List.length_append, wide, ← Nat.add_assoc]

/-- From any turn the loop writes all remaining outputs. -/
theorem outputTurns {k : Nat} {s : State}
    (at_ : AtOutput p H sp g depth I start tx o link cost fee k s)
    (tools : Tools p lib H I start e fee most) (whole : Wire.Tx p I start tx)
    (lined : TxRead.Aligned start tx) (live : ∀ x, I x → H.live start x) (deep : 8 + e ≤ depth)
    (small : (encodeElems (TxRead.body start tx).outputs.val).length ≤ most)
    (room : cost + TxRead.count start (tx + 32) * fee ≤ H.room start)
    (le : k ≤ TxRead.count start (tx + 32)) :
    Served p lib (AtOutput p H sp g depth I start tx o link cost fee
      (TxRead.count start (tx + 32))) s := by
  by_cases lt : k < TxRead.count start (tx + 32)
  · refine (outputTurn at_ tools whole lined live deep small ?_ lt).bind fun t again =>
      outputTurns again tools whole lined live deep small room lt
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
theorem outputsRun (tools : Tools p lib H I s.mem e fee most) (call : Calls outs link S g s)
    (frame : GoFrame p H ⟨S, D, 40⟩ g I s.mem s.mem) (cached : writerAssert.Cached p H s.mem)
    (deep : 8 + e + 136 ≤ D ∧ 8 ≤ e) (arg : s.regs 0 = tx) (whole : Wire.Tx p I s.mem tx)
    (lined : TxRead.Aligned s.mem tx)
    (small : (encodeElems (TxRead.body s.mem tx).outputs.val).length ≤ most)
    (room : outputsCost H fee (TxRead.count s.mem (tx + 32)) ≤ H.room s.mem) :
    Served p lib (Hashed p H S g link 40 (shaOutputs (TxRead.body s.mem tx).outputs.val)
      (outputsCost H fee (TxRead.count s.mem (tx + 32))) s) s := by
  unfold outputsCost at room ⊢
  have user := tools.user
  have live (x : Word) (h : I x) : H.live s.mem x := (frame.safe x h).live
  have push : 8 ≤ D - 136 := by omega
  have reach : 8 + e ≤ D - 136 := by omega
  have text := tools.texts (outs, btcdAMD64HashOutputs) (by simp [texts])
  have base : GoLocals writerAssert p H ⟨S, D, 40⟩ g I s.mem s.mem [(0, 40)] [] 0 s.mem :=
    ⟨frame, .refl, List.forall_mem_nil _, List.forall_mem_nil _, cached⟩
  have count : (readLE s.mem (tx + 40) 8).toNat = TxRead.count s.mem (tx + 32) := by
    rw [TxRead.count, BitVec.add_assoc]
    rfl
  have size : (TxRead.body s.mem tx).outputs.val.length = TxRead.count s.mem (tx + 32) :=
    TxRead.table_length
  refine .block (outsEnter user text base (by omega) call arg) fun t ⟨ht, t0⟩ => ?_
  refine allocate ht (tools.texts _ (by simp [texts]))
    (tools.constants bufferType (by simp [constants])) tools.makes reach t0 (of_decide_eq_true rfl)
    (by omega) (fun t o t0 aligned own _ zero _ ht => ?_)
  have stage : OnOuts p H (S - word 136) g (D - 136) I s.mem o _ _ _ 0 [] t :=
    ⟨ht.run, ⟨ht.locals, 0, 0, .empty own (aligned (by decide)) zero⟩, Nat.le_refl _⟩
  refine .block (outsLoad user text stage t0 (whole.spans.header.field 32 16 (by decide)) rfl rfl)
    fun t ht => ?_
  have at_ : AtOutput p H (S - word 136) g (D - 136) I s.mem tx o link (H.charge 40) fee 0 t := by
    unfold AtOutput
    simpa [encodeElems] using ht
  refine (outputTurns at_ tools whole lined live reach small room (Nat.zero_le _)).bind
    fun t ⟨ht, t0, t3, t1, _⟩ => ?_
  rw [← size, List.take_length] at ht
  obtain ⟨ptr, cap, buffer⟩ := ht.seat.buffer
  refine Served.block (outsMessage user text ht push t0 (by
    rw [t3, ← count, word, BitVec.ofNat_toNat, BitVec.setWidth_eq]) t1 buffer)
    fun t ⟨ht, buffer, t0, t3, t1⟩ => ?_
  have frame' := ht.locals.frame
  have fits := buffer.holds.fits
  have source : Source p H ⟨S - word 136, D - 136, 176⟩ t.mem ptr
      (encodeElems (TxRead.body s.mem tx).outputs.val).length := by
    have cut {P : Word → Prop} (h : Span P ptr cap.toNat) :
        Span P ptr (encodeElems (TxRead.body s.mem tx).outputs.val).length :=
      ⟨by have := h.1; omega, fun i hi => h.2 i (by omega)⟩
    exact ⟨cut buffer.data.read, cut buffer.data.safe, cut buffer.data.off⟩
  refine (tools.sha.single I s.mem (encodeElems (TxRead.body s.mem tx).outputs.val) t
    (ht.run.enter frame' (tools.texts (_, btcdAMD64Sha256) (by simp [texts])) reach (by decide))
    (small.trans_lt tools.short) t3 (by rw [t1]; exact user.legal buffer.data.read fits)
    (by rw [t0]; exact ht.run.source frame' reach (by decide) source)
    (by rw [t0, t3]; exact buffer.holds.bytes)).run fun u ⟨back, hash, effect⟩ => ?_
  rw [ht.run.up] at hash
  refine .block (outsReturn user text (ht.reply push back effect (of_decide_eq_true rfl)
    (by decide) (by decide)) call.canonical) fun w ⟨run, bytes, locals⟩ => .done ⟨?_, ?_, ?_⟩
  · rwa [BitVec.sub_add_cancel] at run
  · rw [BitVec.sub_add_cancel] at bytes
    exact bytes.trans hash
  have done := closed (k := 136) (area := [(0, 40)]) locals frame (by omega)
  rw [← size]
  simpa [GoLocals.parts, word] using done.effect

end BtcLean.Impl.ISA.X86.SigHashes
