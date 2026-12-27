import BtcLean.Impl.ISA.RV64.KeyPathCarry
import BtcLean.Impl.ISA.X86.TaprootSpendRun

/-!
  # The inputs of the Taproot key spend in a later memory on x86-64

  verifyWitnessProgram stores a new object in the engine before it calls
  verifyTaprootKeySpend. The other inputs of the call do not change.

  Checked claims:
  * The arguments of the key spend keep their meaning while their bytes are
    unchanged, and more inputs do no harm.
  * The same holds for the linked code and the constants.
-/

namespace BtcLean.Impl.ISA.X86.Taproot

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (SpendContext)

variable {p : Permissions} {lib : Library} {H : GoHeap} {I J : Word → Prop} {m heap : Memory}
  {r r' w w' : Nat → Word} {ctx : SpendContext} {witness : List (List UInt8)}
  {key sig : List UInt8} {depth less e fee most : Nat}

/-- The arguments keep their meaning if their bytes, their registers and their
words on the stack do. -/
theorem KeySpend.kept (h : KeySpend p lib H e fee I m r w ctx witness key sig most)
    (same : ∀ x, I x → heap x = m x) (sub : ∀ x, I x → J x)
    (regs : ∀ k ∈ [0, 1, 3, 6, 7, 8, 9, 10, 11], r' k = r k)
    (words : ∀ k ∈ [0, 1, 3], w' k = w k) :
    KeySpend p lib H e fee J heap r' w' ctx witness key sig most := by
  have both : ∀ x, p.readable x ∧ I x → heap x = m x := fun x h => same x h.2
  have more : ∀ x, p.readable x ∧ I x → p.readable x ∧ J x := fun x h => ⟨h.1, sub x h.2⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    at regs words
  obtain ⟨r0, r1, r3, r6, r7, r8, r9, r10, r11⟩ := regs
  obtain ⟨w0, w1, w3⟩ := words
  have number : TxRead.count heap (r 9 + 8) = TxRead.count m (r 9 + 8) := by
    unfold TxRead.count
    rw [BitVec.add_assoc]
    exact congrArg BitVec.toNat (read_kept both (h.tx.header.field 16 8 (by decide)))
  have row : TxRead.entry heap (r 9 + 8) ctx.index = TxRead.entry m (r 9 + 8) ctx.index := by
    rw [TxRead.entry, TxRead.entry, show readLE heap (r 9 + 8) 8 = readLE m (r 9 + 8) 8 from
      read_kept both (h.tx.header.field 8 8 (by decide))]
    exact read_kept both (h.tx.ins.field (8 * ctx.index) 8 (by have := h.index.2; omega))
  refine ⟨?_, ?_, h.short, ?_, ?_, ?_, ?_, ?_, ?_, h.annex, fun kind body parsed => ?_⟩
  · rw [r0, r3, r1]
    exact h.keyAt.kept both more
  · rw [r7, r6, r8]
    exact h.sigAt.kept both more
  · rw [r0]
    exact h.full
  · rw [w3]
    exact h.cache.now sub same
  · rw [r9]
    exact (h.tx.kept both).mono fun x at_ => more x at_
  · rw [r9, r10, number]
    exact h.index
  · rw [r9, h.tx.body both]
    exact h.body
  · rw [r9, row]
    exact h.witnessAt.kept (h.tx.input _ h.index.2) both more
  have args : spendArgs kind r' w' = spendArgs kind r w := by
    simp only [spendArgs, r9, r10, r11, w0, w1]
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

/-- All tools stay valid, and a stack with room for one more call is enough. -/
theorem BuildTools.carry (h : BuildTools p lib H depth I m e fee most) (sub : ∀ x, I x → J x)
    (same : ∀ x, I x → heap x = m x) (deep : 8 + e ≤ less) :
    BuildTools p lib H less J heap e fee most := by
  have quiet := h.verify.quiet
  exact {
    verify := {
      h.verify with
      hash := {
        h.verify.hash with
        texts := fun t mem => moved (h.verify.hash.texts t mem) sub same
        constants := fun t mem => held (h.verify.hash.constants t mem) sub same
        types := fun k => held (h.verify.hash.types k) sub same
        buffer := h.verify.hash.buffer.widen sub same
        wire := h.verify.hash.wire.widen sub same
        writers := h.verify.hash.writers.widen sub same
        tagged := h.verify.hash.tagged.widen sub same
        deep := deep }
      texts := fun t mem => moved (h.verify.texts t mem) sub same
      table := held h.verify.table sub same
      annex := h.verify.annex.widen sub same
      quiet := ⟨quiet.1.mono fun x h => ⟨h.1, sub x h.2⟩,
        (read_kept (fun x (at_ : p.readable x ∧ I x) => same x at_.2) quiet.1).trans quiet.2⟩ }
    parse := {
      h.parse with
      texts := fun t mem => moved (h.parse.texts t mem) sub same
      type := held h.parse.type sub same }
    text := moved h.text sub same }

end BtcLean.Impl.ISA.X86.Taproot
