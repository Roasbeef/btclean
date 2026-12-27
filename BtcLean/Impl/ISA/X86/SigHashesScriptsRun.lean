import BtcLean.Impl.ISA.SpentTable
import BtcLean.Impl.ISA.X86.SigHashesScripts
import BtcLean.Impl.ISA.X86.TreeSteps

/-!
  # btcd's hash of all spent scripts on x86-64

  This module joins the blocks of calcHashInputScripts with the calls between
  them. The library serves the allocator and Sum256, and the
  linked code of WriteVarBytes writes the scripts.

  Checked claims:
  * The function writes the SHA-256 hash of the serialized locking
    scripts of all spent outputs to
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

/-- The state at the test of the loop after `k` scripts. -/
def AtScript (p : Permissions) (H : GoHeap) (sp g : Word) (depth : Nat) (I : Word → Prop)
    (start : Memory) (n table len o link : Word) (outs : List TxOut) (first fee k : Nat)
    (s : State) : Prop :=
  OnLocks p H sp g depth I start o (Runs (locks + 162) sp g) (locksFields link n table len o)
    (first + k * fee) (encodeElems ((outs.map TxOut.scriptPubKey).take k)).length
    (encodeElems ((outs.map TxOut.scriptPubKey).take k)) s ∧
    s.regs 0 = o ∧ s.regs 2 = word k ∧ s.regs 1 = n

/-- One turn of the loop writes the next script. -/
theorem scriptTurn (at_ : AtScript p H sp g depth I start n table len o link outs cost fee k s)
    (tools : Tools p lib H I start e fee most)
    (spent : SpentTable (fun x => p.readable x ∧ I x) start table outs long)
    (size : n.toNat = outs.length ∧ len.toNat = outs.length ∧ outs.length < 2 ^ 63)
    (live : ∀ x, I x → H.live start x) (deep : 8 + e ≤ depth)
    (small : (encodeElems (outs.map TxOut.scriptPubKey)).length ≤ most)
    (room : cost + (k + 1) * fee ≤ H.room start) (lt : k < outs.length) :
    Served p lib (AtScript p H sp g depth I start n table len o link outs cost fee (k + 1)) s := by
  obtain ⟨h, r0, r2, r1⟩ := at_
  have user := tools.user
  have text := tools.texts (locks, btcdAMD64HashInputScripts) (by simp [texts])
  have push : 8 ≤ depth := by omega
  have active : k < (outs.map TxOut.scriptPubKey).length := by rwa [List.length_map]
  have row := spent.row k lt
  have item : (outs.map TxOut.scriptPubKey)[k] =
      (TxRead.output start (readLE start (table + word (8 * k)) 8)).scriptPubKey := by
    rw [List.getElem_map, ← row.held]
  have next := elems_next_le active
  have wide : (k + 1) * fee = k * fee + fee := Nat.succ_mul k fee
  refine .block (locksTest user text h push r0 r2 r1 (by omega) (by omega) (by omega)
    (spent.cell lt) rfl row.record rfl rfl rfl) fun t ⟨ht, t0, t3, t1, t7, t6, t8⟩ => ?_
  obtain ⟨ptr, cap, buffer⟩ := ht.seat.buffer
  have frame := ht.seat.locals.frame
  have len : (TxRead.slice start (readLE start (table + word (8 * k)) 8 + 8)).length =
      TxRead.count start (readLE start (table + word (8 * k)) 8 + 8) := List.length_ofFn
  have at16 : readLE start (readLE start (table + word (8 * k)) 8 + 16) 8 =
      readLE start (readLE start (table + word (8 * k)) 8 + 8 + 8) 8 := by
    rw [BitVec.add_assoc]
    rfl
  have bytes : ShaReply.argument t.mem (t.regs 7) (t.regs 6) =
      TxRead.slice start (readLE start (table + word (8 * k)) 8 + 8) := by
    rw [t7, t6, at16]
    exact frame.argument (row.script.mono fun _ h => h.2)
  have code : Script.Sighash.serializeScriptCode
      (TxRead.slice start (readLE start (table + word (8 * k)) 8 + 8)) =
        Codec.encode (outs.map TxOut.scriptPubKey)[k] := by
    rw [item]
    exact Script.Sighash.serializeScriptCode_eq_encode
      (TxRead.script start (readLE start (table + word (8 * k)) 8 + 8))
  have source := Source.input frame (row.script.mono fun _ h => h.1)
    (row.script.mono fun _ h => h.2)
  refine (tools.writers.script I start ptr cap
    (encodeElems ((outs.map TxOut.scriptPubKey).take k))
    (TxRead.slice start (readLE start (table + word (8 * k)) 8 + 8)) t (fun _ h => h)
    (fun _ _ => rfl)
    (ht.run.enter frame (tools.texts (_, btcdAMD64WriteVarBytes) (by simp [texts])) deep
      (by decide))
    t0 ((tools.constants (btcdAMD64WriterITabBase, btcdAMD64WriterITab) (by simp [constants])).now
      frame)
    (by rw [t3]; exact (ht.run.buffer frame deep (by decide) buffer).held)
    (by rw [code]; omega) t1
    (by rw [t6, at16, len]; simp [TxRead.count, word])
    (by rw [t8, len]; exact spent.full k lt)
    (by rw [t7, len]; exact ht.run.source frame deep (by decide) source)
    (by rw [t3, t7, len]; exact buffer.miss (row.script.mono fun x h => live x h.2)) bytes
    (ht.room (by omega))).bind fun u ⟨ret, _, reply, effect⟩ => ?_
  rw [t3, code] at reply
  rw [t3] at effect
  have hu := ht.back push buffer ret reply effect (of_decide_eq_true rfl) (by decide) (by decide)
    (Nat.le_refl _)
  refine Served.block (locksNext user text hu) fun v ⟨hv, v0, v2, v1⟩ => .done ⟨?_, v0, v2, v1⟩
  rwa [elems_step active, List.length_append, wide, ← Nat.add_assoc]

/-- From any turn the loop writes all remaining scripts. -/
theorem scriptTurns {k : Nat} {s : State}
    (at_ : AtScript p H sp g depth I start n table len o link outs cost fee k s)
    (tools : Tools p lib H I start e fee most)
    (spent : SpentTable (fun x => p.readable x ∧ I x) start table outs long)
    (size : n.toNat = outs.length ∧ len.toNat = outs.length ∧ outs.length < 2 ^ 63)
    (live : ∀ x, I x → H.live start x) (deep : 8 + e ≤ depth)
    (small : (encodeElems (outs.map TxOut.scriptPubKey)).length ≤ most)
    (room : cost + outs.length * fee ≤ H.room start) (le : k ≤ outs.length) :
    Served p lib (AtScript p H sp g depth I start n table len o link outs cost fee outs.length)
      s := by
  by_cases lt : k < outs.length
  · refine (scriptTurn at_ tools spent size live deep small ?_ lt).bind fun t again =>
      scriptTurns again tools spent size live deep small room lt
    have : (k + 1) * fee ≤ _ := Nat.mul_le_mul_right fee lt
    omega
  obtain rfl : k = outs.length := by omega
  exact .done at_
termination_by outs.length - k
decreasing_by omega

/-- The function writes the hash of all scripts to the result area. -/
theorem scriptsRun (tools : Tools p lib H I s.mem e fee most) (call : Calls locks link S g s)
    (frame : GoFrame p H ⟨S, D, 64⟩ g I s.mem s.mem) (cached : writerAssert.Cached p H s.mem)
    (deep : 8 + e + 128 ≤ D ∧ 8 ≤ e) (r0 : s.regs 0 = tx) (r3 : s.regs 3 = table)
    (r1 : s.regs 1 = len) (cell : Span (fun x => p.readable x ∧ I x) (tx + 16) 8)
    (count : readLE s.mem (tx + 16) 8 = n)
    (spent : SpentTable (fun x => p.readable x ∧ I x) s.mem table outs long)
    (size : n.toNat = outs.length ∧ len.toNat = outs.length ∧ outs.length < 2 ^ 63)
    (small : (encodeElems (outs.map TxOut.scriptPubKey)).length ≤ most)
    (room : H.charge 40 + outs.length * fee ≤ H.room s.mem) :
    Served p lib
      (Hashed p H S g link 64 (shaScriptPubKeys outs) (H.charge 40 + outs.length * fee) s)
      s := by
  have user := tools.user
  have live (x : Word) (h : I x) : H.live s.mem x := (frame.safe x h).live
  have push : 8 ≤ D - 128 := by omega
  have reach : 8 + e ≤ D - 128 := by omega
  have text := tools.texts (locks, btcdAMD64HashInputScripts) (by simp [texts])
  have base : GoLocals writerAssert p H ⟨S, D, 64⟩ g I s.mem s.mem [(0, 64)] [] 0 s.mem :=
    ⟨frame, .refl, List.forall_mem_nil _, List.forall_mem_nil _, cached⟩
  refine .block (locksEnter user text base (by omega) call r0 r3 r1) fun t ⟨ht, t0⟩ => ?_
  refine allocate ht (tools.texts _ (by simp [texts]))
    (tools.constants bufferType (by simp [constants])) tools.makes reach t0 (of_decide_eq_true rfl)
    (by omega) (fun t o t0 aligned own _ zero _ ht => ?_)
  have stage : OnLocks p H (S - word 128) g (D - 128) I s.mem o _ _ _ 0 [] t :=
    ⟨ht.run, ⟨ht.locals, 0, 0, .empty own (aligned (by decide)) zero⟩, Nat.le_refl _⟩
  refine .block (locksLoad user text stage t0 cell count) fun t ht => ?_
  have at_ : AtScript p H (S - word 128) g (D - 128) I s.mem n table len o link outs
      (H.charge 40) fee 0 t := by
    unfold AtScript
    simpa [encodeElems] using ht
  refine (scriptTurns at_ tools spent size live reach small room (Nat.zero_le _)).bind
    fun t ⟨ht, t0, t2, t1⟩ => ?_
  rw [List.take_of_length_le (List.length_map _).le] at ht
  obtain ⟨ptr, cap, buffer⟩ := ht.seat.buffer
  refine Served.block (locksMessage user text ht push t0 (by
    rw [t2, ← size.1, word, BitVec.ofNat_toNat, BitVec.setWidth_eq]) t1 buffer)
    fun t ⟨ht, buffer, t0, t3, t1⟩ => ?_
  have frame' := ht.locals.frame
  refine (tools.sha.single I s.mem (encodeElems (outs.map TxOut.scriptPubKey)) t
    (ht.run.enter frame' (tools.texts (_, btcdAMD64Sha256) (by simp [texts])) reach (by decide))
    (small.trans_lt tools.short) t3
    (by rw [t1]; exact user.legal buffer.data.read buffer.holds.fits)
    (by rw [t0]; exact ht.run.source frame' reach (by decide) (contents buffer))
    (by rw [t0, t3]; exact buffer.holds.bytes)).run fun u ⟨back, hash, effect⟩ => ?_
  rw [ht.run.up] at hash
  refine .block (locksReturn user text (ht.reply push back effect (of_decide_eq_true rfl)
    (by decide) (by decide)) call.canonical) fun w ⟨run, bytes, locals⟩ => .done ⟨?_, ?_, ?_⟩
  · rwa [BitVec.sub_add_cancel] at run
  · rw [BitVec.sub_add_cancel] at bytes
    exact bytes.trans hash
  have done := closed (k := 128) (area := [(0, 64)]) locals frame (by omega)
  simpa [GoLocals.parts, word] using done.effect

end BtcLean.Impl.ISA.X86.SigHashes
