import BtcLean.Impl.ISA.CachedHashes
import BtcLean.Impl.ISA.TaprootHashed
import BtcLean.Impl.ISA.X86.GoNew
import BtcLean.Impl.ISA.X86.SigHashesParts

/-!
  # The complete run of btcd's newTxSigHashes on x86-64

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

namespace BtcLean.Impl.ISA.X86.SigHashes

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.SigHashes
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Taproot
open BtcLean.Script.Sighash BtcLean.Script.Sighash.Taproot BtcLean.Serialize

variable {p : Permissions} {lib : Library} {H : GoHeap} {S g link tx ptr len cap : Word}
  {D most e fee dear bulk : Nat} {I : Word → Prop} {s : State} {outs : List TxOut}

/-- The heap that the function may take: its result and all hash functions. A call for a spent
script costs `dear`. -/
def fullCost (H : GoHeap) (fee dear ins outs : Nat) : Nat :=
  H.charge 256 + baseCost H fee ins outs + extraCost H fee dear ins

/-- The return of newTxSigHashes to the caller with the stack pointer `S`. The
transaction is `tx`, and it spends `outs`. -/
structure Computed (p : Permissions) (H : GoHeap) (S g link : Word) (D : Nat) (I : Word → Prop)
    (tx : TxBody) (outs : List TxOut) (cost : Nat) (s t : State) : Prop where
  /-- The control state. -/
  run : Runs link S g t
  /-- The result is a new object of 256 bytes. -/
  own : GoLocals.Fresh p H ⟨S, D, 32⟩ I s.mem t.mem [(t.regs 0, 256)]
  /-- The function changes only its spill slots and the heap. -/
  effect : GoEffect p writerAssert H S [(S, 32)] cost s.mem t.mem
  /-- The hash of the outpoints. -/
  prevouts : ShaReply.argument t.mem (t.regs 0 + 96) 32 = shaPrevouts (inputCommitments tx)
  /-- The hash of the sequence numbers. -/
  sequences : ShaReply.argument t.mem (t.regs 0 + 128) 32 = shaSequences (inputCommitments tx)
  /-- The hash of the outputs. -/
  outputs : ShaReply.argument t.mem (t.regs 0 + 160) 32 = shaOutputs tx.outputs.val
  /-- The double hashes for the version 0 rules. -/
  old : ∀ out ∈ outs, ¬TapScript out.scriptPubKey.code.val →
    CachedHashes (fun x => p.readable x) t.mem (t.regs 0) tx
  /-- The hashes for the Taproot rules. -/
  new : ∀ (j : Nat) (input : TxIn) (out : TxOut), tx.inputs.val[j]? = some input →
    outs[j]? = some out → TapScript out.scriptPubKey.code.val → ¬NullPoint input.prevout →
      ISA.Taproot.Hashed (fun x => p.readable x) t.mem (t.regs 0) tx outs

/-- The function returns the hashes that the inputs need. -/
theorem hashesRun (tools : BodyTools p lib H I s.mem e fee most dear bulk)
    (call : Calls body link S g s) (frame : GoFrame p H ⟨S, D, 32⟩ g I s.mem s.mem)
    (cached : writerAssert.Cached p H s.mem)
    (deep : 8 + e + 184 + 288 ≤ D ∧ 48 ≤ e) (r0 : s.regs 0 = tx) (r3 : s.regs 3 = ptr)
    (r1 : s.regs 1 = len) (r7 : s.regs 7 = cap) (given : Inputs p I s.mem tx ptr len outs most)
    (scripts : (encodeElems (outs.map TxOut.scriptPubKey)).length ≤ bulk)
    (room : fullCost H fee dear outs.length (TxRead.count s.mem (tx + 32)) ≤ H.room s.mem) :
    Served p lib (Computed p H S g link D I (TxRead.body s.mem tx) outs
      (fullCost H fee dear outs.length (TxRead.count s.mem (tx + 32))) s) s := by
  have user := tools.tools.user
  have code := tools.code
  have size := given.size
  unfold fullCost at room ⊢
  have base : GoLocals writerAssert p H ⟨S, D, 32⟩ g I s.mem s.mem [(0, 32)] [] 0 s.mem :=
    ⟨frame, .refl, List.forall_mem_nil _, List.forall_mem_nil _, cached⟩
  refine .block (bodyEnter user code base (by omega) call r0 r3 r1 r7) fun t ⟨ht, t0⟩ => ?_
  refine allocate ht (tools.tools.texts _ (by simp [texts])) tools.type tools.makes (by omega) t0
    (of_decide_eq_true rfl) (by omega) fun t o t0 _ own _ _ _ ht => ?_
  have h : Filling p H (S - word 288) g (D - 288) I s.mem o (Runs (body + 73) (S - word 288) g)
      [(288, 8, tx), (296, 8, ptr), (304, 8, len), (312, 8, cap), (280, 8, link)] []
      (0 + H.charge 256) t :=
    ⟨ht.run, ht.locals, own, List.forall_mem_nil _, List.forall_mem_nil _⟩
  rw [Nat.zero_add] at h
  refine .block (bodyLoad user code h t0 (given.whole.spans.header.field 8 16 (by decide)) rfl
    ((congrArg (readLE s.mem · 8) (BitVec.add_assoc tx 8 8).symm).trans (Wire.Tx.count_word _)))
    fun t scan => ?_
  refine (scanTurns user code tools.compares given.scan (by omega) (Nat.zero_le _)
    (fun _ no => by cases no) scan).bind fun t ⟨v0, v1, covers, done⟩ => ?_
  refine Served.block (bodyAsk user code done (by omega)) fun t ⟨h, r0⟩ => ?_
  refine (baseRun tools given (by omega) h r0 (by rw [← size]; omega)).bind
    fun t ⟨w1, w2, w3, d1, d2, d3, h, r0, r3⟩ => ?_
  refine (oldRun tools (by omega) d1 d2 d3 h r0 r3).bind fun t ⟨known, sub, clear, old, h, r0⟩ => ?_
  refine (newRun tools given scripts (by omega) h r0 clear (by rw [← size]; omega)).bind
    fun t ⟨known', sub', new, h, r0⟩ => ?_
  refine Served.block (bodyReturn user code h r0 call.canonical) fun u ⟨run, u0, seat⟩ => .done ?_
  rw [BitVec.sub_add_cancel] at run
  -- The caller's view of the result.
  have effect : GoEffect p writerAssert H S [(S, 32)] (H.charge 256 +
      baseCost H fee outs.length (TxRead.count s.mem (tx + 32)) + extraCost H fee dear outs.length)
      s.mem u.mem := by
    have done := closed (k := 288) (area := [(0, 32)]) seat.locals frame (by omega)
    rw [← size] at done
    simpa [GoLocals.parts, word] using done.effect
  have own : GoLocals.Fresh p H ⟨S, D, 32⟩ I s.mem u.mem [(u.regs 0, 256)] := fun r one => by
    obtain rfl := List.mem_singleton.mp one
    obtain ⟨own, free⟩ := seat.own _ (List.mem_singleton_self _)
    rw [u0]
    exact ⟨own.higher (a := ⟨S, D, 32⟩) (k := 288) frame
      (by change 288 ≤ D; omega), free⟩
  obtain ⟨object, free⟩ := own _ (List.mem_singleton_self _)
  have held : Span p.readable (u.regs 0) 256 := object.read
  have knows {off : Nat} {hash : List UInt8} (h : Knows known' off hash) :
      ShaReply.argument u.mem (u.regs 0 + word off) 32 = hash := by
    rw [u0]
    exact h.at seat.holds
  have base {off : Nat} {w : Nat → Word} {hash : List UInt8} (d : Digest w hash)
      (mem : ∀ f ∈ quad off w, f ∈ quad 160 w3 ++ quad 128 w2 ++ quad 96 w1) :
      ShaReply.argument u.mem (u.regs 0 + word off) 32 = hash :=
    knows ⟨w, fun f one => sub' f (sub f (mem f one)), d⟩
  have p1 := base d1 (by known_part)
  have p2 := base d2 (by known_part)
  have p3 := base d3 (by known_part)
  have covers (j : Nat) (lt : j < outs.length) :=
    covers j (by omega)
  have tap (j : Nat) (lt : j < outs.length) : TapAt s.mem (spentRow s.mem ptr j) ↔
      TapScript outs[j].scriptPubKey.code.val := by
    have row := given.spent.row j lt
    rw [← row.held]
    exact tapAt_iff
  refine ⟨run, own, effect, p1, p2, p3, fun out mem kind => ?_,
    fun j input out at_ one kind some => ?_⟩
  · obtain ⟨j, lt, rfl⟩ := List.mem_iff_getElem.mp mem
    obtain ⟨q1, q2, q3⟩ := old ((covers j lt).1 (mt (tap j lt).mp kind))
    have q1 := knows (q1.more sub')
    rw [show u.regs 0 + word 0 = u.regs 0 from BitVec.add_zero _] at q1
    exact ⟨⟨by have := held.1; omega, fun i hi => held.2 i (by omega)⟩, q1, knows (q2.more sub'),
      knows (q3.more sub')⟩
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.mp one
  obtain ⟨small, rfl⟩ := List.getElem?_eq_some_iff.mp at_
  have point : (TxRead.body s.mem tx).inputs.val[j]'small =
      TxRead.input s.mem (TxRead.entry s.mem (tx + 8) j) := List.getElem_ofFn _
  obtain ⟨q1, q2⟩ := new ((covers j lt).2 ((tap j lt).mpr kind) fun null =>
    some (by rw [point]; exact nullAt_input null))
  exact ⟨(New.of_owned object free).ne_nil (n := 256) (by decide),
    held.field 96 160 (by decide), p1, p2, p3, knows q1, knows q2⟩

end BtcLean.Impl.ISA.X86.SigHashes
