import BtcLean.Impl.ISA.GoReads
import BtcLean.Impl.ISA.RV64.ProgramTools
import BtcLean.Impl.ISA.RV64.TaprootSpendRun

/-!
  # The inputs of the Taproot key spend in a later memory on RV64

  verifyWitnessProgram stores a new object in the engine before it calls
  verifyTaprootKeySpend. The other inputs of the call do not change.

  Checked claims:
  * The arguments of the key spend keep their meaning while their bytes are
    unchanged, and more inputs do no harm.
  * The same holds for the linked code and the constants.
-/

namespace BtcLean.Impl.ISA.RV64.Taproot

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (SpendContext)
open BtcLean.Script.Taproot (annex?)

variable {p : Permissions} {lib : Library} {H : GoHeap} {I J : Word → Prop} {m heap : Memory}
  {r r' : Nat → Word} {ctx : SpendContext} {witness : List (List UInt8)} {key sig : List UInt8}
  {depth less e fee most : Nat}

/-- The witness keeps its last item. -/
theorem _root_.BtcLean.Impl.ISA.Taproot.WitnessLast.kept {P Q : Word → Prop} {row : Word}
    (h : WitnessLast P m row witness) (record : Span P row 96)
    (same : ∀ x, P x → heap x = m x) (sub : ∀ x, P x → Q x) : WitnessLast Q heap row witness := by
  have at_ : lastItem heap row witness = lastItem m row witness := by
    unfold lastItem
    rw [show readLE heap (row + 64) 8 = _ from read_kept same (record.field 64 8 (by decide))]
  have len : readLE heap (row + 72) 8 = readLE m (row + 72) 8 :=
    read_kept same (record.field 72 8 (by decide))
  refine ⟨len.trans h.count, h.fits, fun two => by rw [at_]; exact h.aligned two,
    fun two => by rw [at_]; exact (h.header two).mono sub, fun bytes two last => ?_,
    fun bytes two last some_ => ?_⟩
  · rw [at_]
    have head := h.header two
    have now := (h.item bytes two last).kept same head
    exact { now with span := now.span.mono sub }
  rw [at_, show readLE heap (lastItem m row witness) 8 = readLE m (lastItem m row witness) 8 from
    read_kept same (by simpa using (h.header two).field 0 8 (by decide))]
  exact h.place bytes two last some_

/-- The parts of the transaction stay aligned. -/
theorem lined_kept {P : Word → Prop} {tx : Word} (h : TxRead.Aligned m tx)
    (spans : TxRead.Spans P m tx) (same : ∀ x, P x → heap x = m x) :
    TxRead.Aligned heap tx := by
  have header (off : Nat) (fits : off + 8 ≤ 64) :
      readLE heap (tx + word off) 8 = readLE m (tx + word off) 8 :=
    read_kept same (spans.header.field off 8 fits)
  have ins : readLE heap (tx + 8) 8 = readLE m (tx + 8) 8 := header 8 (by decide)
  have outs : readLE heap (tx + 32) 8 = readLE m (tx + 32) 8 := header 32 (by decide)
  have numIn : TxRead.count heap (tx + 8) = TxRead.count m (tx + 8) := by
    unfold TxRead.count
    rw [BitVec.add_assoc]
    exact congrArg BitVec.toNat (header 16 (by decide))
  have numOut : TxRead.count heap (tx + 32) = TxRead.count m (tx + 32) := by
    unfold TxRead.count
    rw [BitVec.add_assoc]
    exact congrArg BitVec.toNat (header 40 (by decide))
  refine ⟨h.header, by rw [ins]; exact h.ins, by rw [outs]; exact h.outs, fun j hj => ?_,
    fun j hj => ?_⟩
  · rw [numIn] at hj
    rw [TxRead.entry, ins, read_kept same (spans.ins.field (8 * j) 8 (by omega))]
    exact h.input j hj
  rw [numOut] at hj
  rw [TxRead.entry, outs, read_kept same (spans.outs.field (8 * j) 8 (by omega))]
  exact h.output j hj

/-- The arguments keep their meaning if their bytes and their registers do. -/
theorem KeySpend.kept (h : KeySpend p lib H e fee I m r ctx witness key sig most)
    (same : ∀ x, I x → heap x = m x) (sub : ∀ x, I x → J x)
    (regs : ∀ k ∈ [10, 11, 12, 13, 14, 15, 16, 17, 8, 9, 19, 20], r' k = r k) :
    KeySpend p lib H e fee J heap r' ctx witness key sig most := by
  have both : ∀ x, p.readable x ∧ I x → heap x = m x := fun x h => same x h.2
  have more : ∀ x, p.readable x ∧ I x → p.readable x ∧ J x := fun x h => ⟨h.1, sub x h.2⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at regs
  obtain ⟨r10, r11, r12, r13, r14, r15, r16, r17, r8, r9, r19, r20⟩ := regs
  have number : TxRead.count heap (r 16 + 8) = TxRead.count m (r 16 + 8) := by
    unfold TxRead.count
    rw [BitVec.add_assoc]
    exact congrArg BitVec.toNat (read_kept both (h.tx.header.field 16 8 (by decide)))
  have row : TxRead.entry heap (r 16 + 8) ctx.index = TxRead.entry m (r 16 + 8) ctx.index := by
    rw [TxRead.entry, TxRead.entry, show readLE heap (r 16 + 8) 8 = readLE m (r 16 + 8) 8 from
      read_kept both (h.tx.header.field 8 8 (by decide))]
    exact read_kept both (h.tx.ins.field (8 * ctx.index) 8 (by have := h.index.2; omega))
  refine ⟨?_, ?_, h.short, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h.annex, fun kind body parsed => ?_⟩
  · rw [r10, r11, r12]
    exact h.keyAt.kept both more
  · rw [r13, r14, r15]
    exact h.sigAt.kept both more
  · rw [r10]
    exact h.full
  · rw [r20]
    exact h.cache.now sub same
  · rw [r16]
    exact (h.tx.kept both).mono fun x at_ => more x at_
  · rw [r16]
    exact lined_kept h.lined h.tx both
  · rw [r16, r17, number]
    exact h.index
  · rw [r16, h.tx.body both]
    exact h.body
  · rw [r16, row]
    exact h.witnessAt.kept (h.tx.input _ h.index.2) both more
  have args : spendArgs kind r' = spendArgs kind r := by
    simp only [spendArgs, r19, r16, r17, r8, r9]
  rw [args]
  exact (h.given kind body parsed).kept same sub

/-- Linked code stays in place. -/
private theorem moved {t : Word × Array (BitVec 8)} (h : Linked p I m t)
    (sub : ∀ x, I x → J x) (same : ∀ x, I x → heap x = m x) : Linked p J heap t :=
  ⟨h.1, h.2.1.mono sub, fun i hi => (same _ (h.2.1.2 i hi)).trans (h.2.2 i hi)⟩

/-- Constants stay in place. -/
private theorem held {t : Word × Array (BitVec 8)} (h : Constant p I m t)
    (sub : ∀ x, I x → J x) (same : ∀ x, I x → heap x = m x) : Constant p J heap t :=
  ⟨h.1, h.2.1.mono sub, fun i hi => (same _ (h.2.1.2 i hi)).trans (h.2.2 i hi)⟩

/-- All tools stay valid, and a deeper stack does no harm. -/
theorem BuildTools.carry (h : BuildTools p lib H depth I m e fee most) (sub : ∀ x, I x → J x)
    (same : ∀ x, I x → heap x = m x) (deep : e ≤ less) :
    BuildTools p lib H less J heap e fee most := by
  obtain ⟨⟨hash, texts, table, annex, quiet⟩, ⟨parse, type, schnorr, errors⟩, text⟩ := h
  refine ⟨⟨{ hash with
      texts := fun t mem => moved (hash.texts t mem) sub same
      constants := fun t mem => held (hash.constants t mem) sub same
      types := fun k => held (hash.types k) sub same
      buffer := hash.buffer.widen sub same
      wire := hash.wire.widen sub same
      writers := hash.writers.widen sub same
      tagged := hash.tagged.widen sub same
      deep := deep }, fun t mem => moved (texts t mem) sub same, held table sub same,
      annex.widen sub same, ⟨quiet.1.mono fun x h => ⟨h.1, sub x h.2⟩, ?_⟩⟩,
    ⟨fun t mem => moved (parse t mem) sub same, held type sub same, schnorr, errors⟩,
    moved text sub same⟩
  exact (read_kept (fun x (at_ : p.readable x ∧ I x) => same x at_.2) quiet.1).trans quiet.2

end BtcLean.Impl.ISA.RV64.Taproot
