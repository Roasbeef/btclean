import BtcLean.Impl.ISA.CachedHashes
import BtcLean.Impl.ISA.RV64.SigHashesParts
import BtcLean.Impl.ISA.TaprootHashed

/-!
  # The complete run of btcd's newTxSigHashes on RV64

  NewEngine calls newTxSigHashes when the caller passes no cached hashes and the
  input spends a witness program. This module follows the function from its call
  to its return.

  Checked claims:
  * The function returns a new object with the hashes of the outpoints, the
    sequence numbers and the outputs.
  * If one spent script is not a Taproot program, the object also holds the
    double hashes for the version 0 rules.
  * If one input with a regular outpoint spends a Taproot program, the object
    also holds the hashes of the spent amounts and scripts.
-/

namespace BtcLean.Impl.ISA.RV64.SigHashes

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64.Taproot
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.SigHashes
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.Sighash BtcLean.Script.Sighash.Taproot BtcLean.Serialize

variable {p : Permissions} {lib : Library} {H : GoHeap} {tx ptr len cap : Word}
  {D most e fee : Nat} {I : Word → Prop} {s : State} {outs : List TxOut}

/-- The heap that the function may take: its result and all hash functions. -/
def fullCost (H : GoHeap) (fee ins outs : Nat) : Nat :=
  H.charge 256 + baseCost H fee ins outs + extraCost H fee ins

/-- The return of newTxSigHashes to the caller of the state `s`. The
transaction is `tx`, and it spends `outs`. -/
structure Computed (p : Permissions) (H : GoHeap) (D : Nat) (I : Word → Prop) (tx : TxBody)
    (outs : List TxOut) (cost : Nat) (s t : State) : Prop where
  /-- The control state. -/
  back : Back s t
  /-- The result is a new object of 256 bytes. -/
  own : GoLocals.Fresh p H ⟨s.regs 2, D, 40⟩ I s.mem t.mem [(t.regs 10, 256)]
  /-- The function changes only its spill slots and the heap. -/
  effect : GoEffect p writerAssert H (s.regs 2) [(s.regs 2 + 8, 32)] cost s.mem t.mem
  /-- The hash of the outpoints. -/
  prevouts : ShaReply.argument t.mem (t.regs 10 + 96) 32 = shaPrevouts (inputCommitments tx)
  /-- The hash of the sequence numbers. -/
  sequences : ShaReply.argument t.mem (t.regs 10 + 128) 32 = shaSequences (inputCommitments tx)
  /-- The hash of the outputs. -/
  outputs : ShaReply.argument t.mem (t.regs 10 + 160) 32 = shaOutputs tx.outputs.val
  /-- The double hashes for the version 0 rules. -/
  old : ∀ out ∈ outs, ¬TapScript out.scriptPubKey.code.val →
    CachedHashes (fun x => p.readable x) t.mem (t.regs 10) tx
  /-- The hashes for the Taproot rules. -/
  new : ∀ (j : Nat) (input : TxIn) (out : TxOut), tx.inputs.val[j]? = some input →
    outs[j]? = some out → TapScript out.scriptPubKey.code.val → ¬NullPoint input.prevout →
      ISA.Taproot.Hashed (fun x => p.readable x) t.mem (t.regs 10) tx outs

/-- The function returns the hashes that the inputs need. -/
theorem hashesRun (tools : BodyTools p lib H I s.mem e fee most) (pc : s.pc = body)
    (frame : GoFrame p H ⟨s.regs 2, D, 40⟩ (s.regs 27) I s.mem s.mem)
    (cached : writerAssert.Cached p H s.mem) (deep : e + 176 + 280 ≤ D ∧ 40 ≤ e)
    (even : s.regs 1 &&& ~~~1 = s.regs 1) (r10 : s.regs 10 = tx) (r11 : s.regs 11 = ptr)
    (r12 : s.regs 12 = len) (r13 : s.regs 13 = cap) (given : Inputs p I s.mem tx ptr len outs most)
    (room : fullCost H fee outs.length (TxRead.count s.mem (tx + 32)) ≤ H.room s.mem) :
    Served p lib (Computed p H D I (TxRead.body s.mem tx) outs
      (fullCost H fee outs.length (TxRead.count s.mem (tx + 32))) s) s := by
  have code := tools.code
  have size := given.size
  unfold fullCost at room ⊢
  have base : GoLocals writerAssert p H ⟨s.regs 2, D, 40⟩ (s.regs 27) I s.mem s.mem [(8, 32)] [] 0
      s.mem := ⟨frame, .refl, List.forall_mem_nil _, List.forall_mem_nil _, cached⟩
  refine .block (bodyEnter code base (by omega) pc rfl rfl rfl r10 r11 r12 r13)
    fun t ⟨ht, t1, t10⟩ => ?_
  refine allocate ht (tools.tools.texts (btcdRV64NewObjectTrampolineBase, _) (by simp [texts]))
    (tools.tools.texts (btcdRV64NewObjectBase, _) (by simp [texts])) tools.type tools.makes
    (by omega) t1 (by decide) t10 (of_decide_eq_true rfl) (by omega)
    fun t o t10 _ own _ _ _ ht => ?_
  have h : Filling p H (s.regs 2 - word 280) (s.regs 27) (D - 280) I s.mem o (body + 66)
      (givenFields (s.regs 1) tx ptr len cap) [] (0 + H.charge 256) t :=
    ⟨ht.pc, ht.stack, ht.thread, ht.locals, own, List.forall_mem_nil _, List.forall_mem_nil _⟩
  rw [Nat.zero_add] at h
  refine .block (bodyLoad code h t10 given.whole.lined.header
    (given.whole.spans.header.field 8 16 (by decide)) rfl
    (n := word (TxRead.count s.mem (tx + 8))) (by
      rw [TxRead.count, word, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_assoc]
      rfl)) fun t scan => ?_
  refine (scanTurns code tools.compares given.scan (Nat.zero_le _) (fun _ no => by cases no)
    scan).bind fun t ⟨v0, v1, covers, done⟩ => ?_
  refine Served.block (bodyAsk code done) fun t ⟨h, r1, r10⟩ => ?_
  refine (baseRun tools given (by omega) h r1 r10 (by rw [← size]; omega)).bind
    fun t ⟨w1, w2, w3, d1, d2, d3, h, r10⟩ => ?_
  refine (oldRun tools (by omega) d1 d2 d3 h r10).bind
    fun t ⟨known, sub, clear, old, h, r10⟩ => ?_
  refine (newRun tools given (by omega) h r10 clear (by rw [← size]; omega)).bind
    fun t ⟨known', sub', new, h, r10⟩ => ?_
  refine Served.block (bodyReturn code h r10 even) fun u ⟨upc, u2, u27, u10, seat⟩ => .done ?_
  -- The caller's view of the result.
  have effect : GoEffect p writerAssert H (s.regs 2) [(s.regs 2 + 8, 32)] (H.charge 256 +
      baseCost H fee outs.length (TxRead.count s.mem (tx + 32)) + extraCost H fee outs.length)
      s.mem u.mem := by
    have done := (seat.locals.higher (k := 280) (a := ⟨s.regs 2, D, 40⟩) (area := [(8, 32)])
      (l := []) frame (by dsimp only; omega)).effect
    rw [← size] at done
    exact done
  have own : GoLocals.Fresh p H ⟨s.regs 2, D, 40⟩ I s.mem u.mem [(u.regs 10, 256)] :=
    fun r one => by
      obtain rfl := List.mem_singleton.mp one
      obtain ⟨own, free⟩ := seat.own _ (List.mem_singleton_self _)
      rw [u10]
      exact ⟨own.higher (a := ⟨s.regs 2, D, 40⟩) (k := 280) frame
        (by change 280 ≤ D; omega), free⟩
  obtain ⟨object, free⟩ := own _ (List.mem_singleton_self _)
  have held : Span p.readable (u.regs 10) 256 := object.read
  have knows {off : Nat} {hash : List UInt8} (h : Knows known' off hash) :
      ShaReply.argument u.mem (u.regs 10 + word off) 32 = hash := by
    rw [u10]
    exact h.at seat.holds
  have base {off : Nat} {w : Nat → Word} {hash : List UInt8} (d : Digest w hash)
      (mem : ∀ f ∈ quad off w, f ∈ quad 160 w3 ++ (quad 128 w2 ++ quad 96 w1)) :
      ShaReply.argument u.mem (u.regs 10 + word off) 32 = hash :=
    knows ⟨w, fun f one => sub' f (sub f (mem f one)), d⟩
  have p1 := base d1 (by part_of_known)
  have p2 := base d2 (by part_of_known)
  have p3 := base d3 (by part_of_known)
  have covers (j : Nat) (lt : j < outs.length) := covers j (by omega)
  have tap (j : Nat) (lt : j < outs.length) : TapAt s.mem (spentRow s.mem ptr j) ↔
      TapScript outs[j].scriptPubKey.code.val := by
    have row := given.spent.row j lt
    rw [← row.held]
    exact tapAt_iff
  refine ⟨⟨upc, u2.trans (BitVec.sub_add_cancel _ _), u27⟩, own, effect, p1, p2, p3,
    fun out mem kind => ?_, fun j input out at_ one kind some => ?_⟩
  · obtain ⟨j, lt, rfl⟩ := List.mem_iff_getElem.mp mem
    obtain ⟨q1, q2, q3⟩ := old ((covers j lt).1 (mt (tap j lt).mp kind))
    have q1 := knows (q1.more sub')
    rw [show u.regs 10 + word 0 = u.regs 10 from BitVec.add_zero _] at q1
    exact ⟨⟨by have := held.1; omega, fun i hi => held.2 i (by omega)⟩, q1, knows (q2.more sub'),
      knows (q3.more sub')⟩
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.mp one
  obtain ⟨small, rfl⟩ := List.getElem?_eq_some_iff.mp at_
  have point : (TxRead.body s.mem tx).inputs.val[j]'small =
      TxRead.input s.mem (TxRead.entry s.mem (tx + 8) j) := List.getElem_ofFn _
  obtain ⟨q1, q2⟩ := new ((covers j lt).2 ((tap j lt).mpr kind) fun null =>
    some (by rw [point]; exact nullAt_input null))
  exact ⟨fun nil => free 0 (by dsimp only; decide) (by simpa [nil, word] using H.nil s.mem),
    held.field 96 160 (by decide), p1, p2, p3, knows q1, knows q2⟩

end BtcLean.Impl.ISA.RV64.SigHashes
