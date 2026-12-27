import BtcLean.Impl.ISA.RV64.LeafHashRun
import BtcLean.Impl.ISA.RV64.SigHashesScripts
import BtcLean.Impl.ISA.SpentTable

/-!
  # btcd's hash of all spent scripts on RV64

  This module joins the blocks of calcHashInputScripts with the calls between
  them. The library serves the allocator and Sum256, and the linked code of
  WriteVarBytes writes the scripts.

  Checked claims:
  * The function writes the SHA-256 hash of the scripts of all spent outputs to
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

/-- The state at the test of the loop after `k` scripts. -/
def AtScript (p : Permissions) (H : GoHeap) (sp g : Word) (depth : Nat) (I : Word → Prop)
    (start : Memory) (n table len o link : Word) (outs : List TxOut) (first fee k : Nat)
    (s : State) : Prop :=
  OnLocks p H sp g depth I start o (locks + 174) (locksFields link n table len o)
    (first + k * fee) (encodeElems ((outs.map TxOut.scriptPubKey).take k)).length
    (encodeElems ((outs.map TxOut.scriptPubKey).take k)) s ∧
    s.regs 10 = o ∧ s.regs 6 = word k ∧ s.regs 5 = n

/-- One turn of the loop writes the next script. -/
theorem scriptTurn (at_ : AtScript p H sp g depth I start n table len o link outs cost fee k s)
    (tools : Tools p lib H I start e fee most)
    (spent : SpentTable (fun x => p.readable x ∧ I x) start table outs long)
    (lined : table.toNat % 8 = 0)
    (size : n.toNat = outs.length ∧ len.toNat = outs.length ∧ outs.length < 2 ^ 63)
    (live : ∀ x, I x → H.live start x) (deep : e ≤ depth)
    (small : (encodeElems (outs.map TxOut.scriptPubKey)).length ≤ most)
    (room : cost + (k + 1) * fee ≤ H.room start) (lt : k < outs.length) :
    Served p lib (AtScript p H sp g depth I start n table len o link outs cost fee (k + 1)) s := by
  obtain ⟨h, r10, r6, r5⟩ := at_
  have text := tools.texts (locks, btcdRV64HashInputScripts) (by simp [texts])
  have active : k < (outs.map TxOut.scriptPubKey).length := by rwa [List.length_map]
  have row := spent.row k lt
  have item : (outs.map TxOut.scriptPubKey)[k] =
      (TxRead.output start (readLE start (table + word (8 * k)) 8)).scriptPubKey := by
    rw [List.getElem_map, ← row.held]
  have next := elems_next_le active
  have wide : (k + 1) * fee = k * fee + fee := Nat.succ_mul k fee
  have part (off : Nat) (fits : off + 8 ≤ 32) (even : off % 8 = 0) :
      DataAccess p.readable (readLE start (table + word (8 * k)) 8 + word off) 8 ∧
        ∀ m, GoFrame p H ⟨sp, depth, 192⟩ g I start m →
          readLE m (readLE start (table + word (8 * k)) 8 + word off) 8 =
            readLE start (readLE start (table + word (8 * k)) 8 + word off) 8 := by
    have span := row.record.field off 8 fits
    exact ⟨⟨lined_word row.lined even, span.mono fun _ h => h.1⟩,
      fun m f => f.read (span.mono fun _ h => h.2)⟩
  refine .block (locksTest text h r10 r6 r5 (by omega) (by omega) (by omega)
    ⟨(cell spent.cells lined h.seat.locals.frame lt).1, fun m f => (cell spent.cells lined f lt).2⟩
    (part 8 (by decide) (by decide)) (part 16 (by decide) (by decide))
    (part 24 (by decide) (by decide))) fun t ⟨ht, t1, t10, t11, t12, t13, t14, t15⟩ => ?_
  obtain ⟨ptr, cap, buffer⟩ := ht.seat.buffer
  have frame := ht.seat.locals.frame
  have len : (TxRead.slice start (readLE start (table + word (8 * k)) 8 + 8)).length =
      TxRead.count start (readLE start (table + word (8 * k)) 8 + 8) := List.length_ofFn
  have at16 : readLE start (readLE start (table + word (8 * k)) 8 + word 16) 8 =
      readLE start (readLE start (table + word (8 * k)) 8 + 8 + 8) 8 := by
    rw [BitVec.add_assoc]
    rfl
  have bytes : ShaReply.argument t.mem (t.regs 13) (t.regs 14) =
      TxRead.slice start (readLE start (table + word (8 * k)) 8 + 8) := by
    rw [t13, t14, at16]
    exact frame.argument (row.script.mono fun _ h => h.2)
  have code : Script.Sighash.serializeScriptCode
      (TxRead.slice start (readLE start (table + word (8 * k)) 8 + 8)) =
        Codec.encode (outs.map TxOut.scriptPubKey)[k] := by
    rw [item]
    exact Script.Sighash.serializeScriptCode_eq_encode
      (TxRead.script start (readLE start (table + word (8 * k)) 8 + 8))
  have source := (Source.input frame (row.script.mono fun _ h => h.1)
    (row.script.mono fun _ h => h.2)).enter (top := 56) frame deep (by dsimp only; decide)
  refine (tools.writers.script I start ptr cap
    (encodeElems ((outs.map TxOut.scriptPubKey).take k))
    (TxRead.slice start (readLE start (table + word (8 * k)) 8 + 8)) t (fun _ h => h)
    (fun _ _ => rfl)
    (ht.enter (tools.texts (_, btcdRV64WriteVarBytes) (by simp [texts])) deep (by decide) t1
      (by decide))
    t10 ((tools.constants (btcdRV64WriterITabBase, btcdRV64WriterITab) (by simp [constants])).now
      frame)
    (by rw [t11, ht.stack]; exact (buffer.enter frame deep (by dsimp only; decide)).held)
    (by rw [code]; omega) t12 (by rw [t14, at16, len]; simp [TxRead.count, word])
    (by rw [t15, len]; exact spent.full k lt)
    (by rw [t13, len, ht.stack]; exact source)
    (by rw [t11, t13, len]; exact buffer.miss (row.script.mono fun x h => live x h.2)) bytes
    (ht.room (by omega))).bind fun u ⟨ret, _, reply, effect⟩ => ?_
  rw [t11, code] at reply
  rw [t11] at effect
  have hu := ht.back buffer ret t1 reply effect (of_decide_eq_true rfl) (by decide) (by decide)
    (Nat.le_refl _)
  refine Served.block (locksNext text hu) fun v ⟨hv, v10, v6, v5⟩ => .done ⟨?_, v10, v6, v5⟩
  rwa [elems_step active, List.length_append, wide, ← Nat.add_assoc]

/-- From any turn the loop writes all remaining scripts. -/
theorem scriptTurns {k : Nat} {s : State}
    (at_ : AtScript p H sp g depth I start n table len o link outs cost fee k s)
    (tools : Tools p lib H I start e fee most)
    (spent : SpentTable (fun x => p.readable x ∧ I x) start table outs long)
    (lined : table.toNat % 8 = 0)
    (size : n.toNat = outs.length ∧ len.toNat = outs.length ∧ outs.length < 2 ^ 63)
    (live : ∀ x, I x → H.live start x) (deep : e ≤ depth)
    (small : (encodeElems (outs.map TxOut.scriptPubKey)).length ≤ most)
    (room : cost + outs.length * fee ≤ H.room start) (le : k ≤ outs.length) :
    Served p lib (AtScript p H sp g depth I start n table len o link outs cost fee outs.length)
      s := by
  by_cases lt : k < outs.length
  · refine (scriptTurn at_ tools spent lined size live deep small ?_ lt).bind fun t again =>
      scriptTurns again tools spent lined size live deep small room lt
    have : (k + 1) * fee ≤ _ := Nat.mul_le_mul_right fee lt
    omega
  obtain rfl : k = outs.length := by omega
  exact .done at_
termination_by outs.length - k
decreasing_by omega

/-- The function writes the hash of all scripts to the result area. -/
theorem scriptsRun (tools : Tools p lib H I s.mem e fee most) (pc : s.pc = locks)
    (frame : GoFrame p H ⟨s.regs 2, D, 72⟩ (s.regs 27) I s.mem s.mem)
    (cached : writerAssert.Cached p H s.mem) (deep : e + 120 ≤ D)
    (even : s.regs 1 &&& ~~~1 = s.regs 1) (r10 : s.regs 10 = tx) (r11 : s.regs 11 = table)
    (r12 : s.regs 12 = len) (whole : Tx p I s.mem tx)
    (spent : SpentTable (fun x => p.readable x ∧ I x) s.mem table outs long)
    (lined : table.toNat % 8 = 0)
    (size : (readLE s.mem (tx + 16) 8).toNat = outs.length ∧ len.toNat = outs.length ∧
      outs.length < 2 ^ 63)
    (small : (encodeElems (outs.map TxOut.scriptPubKey)).length ≤ most)
    (room : H.charge 40 + outs.length * fee ≤ H.room s.mem) :
    Served p lib (Hashed p H 64 (shaScriptPubKeys outs) (H.charge 40 + outs.length * fee) s) s := by
  have live (x : Word) (h : I x) : H.live s.mem x := (frame.safe x h).live
  have reach : e ≤ D - 120 := by omega
  have text := tools.texts (locks, btcdRV64HashInputScripts) (by simp [texts])
  have base : GoLocals writerAssert p H ⟨s.regs 2, D, 72⟩ (s.regs 27) I s.mem s.mem [(8, 64)] [] 0
      s.mem := ⟨frame, .refl, List.forall_mem_nil _, List.forall_mem_nil _, cached⟩
  refine .block (locksEnter text base (by omega) pc rfl rfl rfl r10 r11 r12)
    fun t ⟨ht, t5, t6⟩ => ?_
  refine .block (ht.wiped (Linked.slice text 56 (by decide +kernel)) t5 t6
    (of_decide_eq_true rfl) (by decide) (by decide)) fun u ⟨hu, _⟩ => ?_
  refine .block (locksAsk text hu) fun t ⟨ht, t1, t10⟩ => ?_
  refine allocate ht (tools.texts _ (by simp [texts])) (tools.texts _ (by simp [texts]))
    (tools.constants bufferType (by simp [constants])) tools.makes reach t1 (by decide) t10
    (of_decide_eq_true rfl) (by omega) (fun t o t10 aligned own _ zero _ ht => ?_)
  have stage : OnLocks p H (s.regs 2 - word 120) (s.regs 27) (D - 120) I s.mem o _ _ _ 0 [] t :=
    ⟨ht.pc, ht.stack, ht.thread, ⟨ht.locals, 0, 0, .empty own (aligned (by decide)) zero⟩,
      Nat.le_refl _⟩
  refine .block (locksLoad text stage t10
    (whole.field ht.locals.frame 16 (by decide) (by decide)).1
    fun m f => (whole.field f 16 (by decide) (by decide)).2) fun t ⟨ht, t10, t6, t5⟩ => ?_
  have at_ : AtScript p H (s.regs 2 - word 120) (s.regs 27) (D - 120) I s.mem
      (readLE s.mem (tx + 16) 8) table len o (s.regs 1) outs (0 + H.charge 40) fee 0 t := by
    refine ⟨?_, t10, t6, t5⟩
    simpa [encodeElems] using ht
  refine (scriptTurns at_ tools spent lined size live reach small (by omega) (Nat.zero_le _)).bind
    fun t ⟨ht, t10, t6, t5⟩ => ?_
  rw [List.take_of_length_le (by rw [List.length_map])] at ht
  obtain ⟨ptr, cap, buffer⟩ := ht.seat.buffer
  refine Served.block (locksMessage text ht t10 (by
    rw [t6, ← size.1, word, BitVec.ofNat_toNat, BitVec.setWidth_eq]) t5 buffer)
    fun t ⟨ht, buffer, t1, t10, t11, t12⟩ => ?_
  refine digest ht tools reach t1 (by decide) t10 t11 (by rw [t12]; exact buffer.holds.fits)
    (by rw [t12]; have := buffer.holds.small; omega) small
    (contents buffer) buffer.holds.bytes (of_decide_eq_true rfl) fun u hash _ hu => ?_
  refine .block (locksReturn text hu even) fun w ⟨wpc, w2, w27, bytes, locals⟩ =>
    .done ⟨⟨wpc, w2.trans (BitVec.sub_add_cancel _ _), w27⟩, ?_, ?_⟩
  · rw [show s.regs 2 + 8 = s.regs 2 - word 120 + word 128 by
      rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl]
    exact bytes.trans hash
  have done := (locals.weaken (Nat.le_of_eq (Nat.zero_add _).symm)).higher (k := 120)
    (a := ⟨s.regs 2, D, 72⟩) (area := [(8, 64)]) (l := []) frame (by dsimp only; omega)
  exact done.effect.weaken (by omega)

end BtcLean.Impl.ISA.RV64.SigHashes
