import BtcLean.Impl.ISA.RV64.CheckGiven

/-!
  # The code and constants for btcd's signature opcodes on RV64

  These inputs of the signature opcodes do not depend on the engine. So they can be
  given before NewEngine makes one.

  Checked claims:
  * With the transaction and the index in the engine, they give all inputs of the
    signature opcodes.
-/

namespace BtcLean.Impl.ISA.RV64

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Multisig (Seen)
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.RV64.Execute (vectorFlag)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (LiveTables)

/-- The code and the constants of the signature opcodes are inputs in `I`, and they
have their linked bytes in the memory `m`. -/
structure SignatureImage (p : Permissions) (S V E : Service) (I : Word → Prop) (m : Memory) :
    Prop where
  /-- The code. -/
  texts : ∀ t ∈ Multisig.texts ++ OpCheckSig.texts, Linked p I m t
  /-- The type descriptors and constants. -/
  datas : ∀ t ∈ (btcdRV64ScriptErrorPointerTypeBase, btcdRV64ScriptErrorPointerType) ::
    Multisig.datas, Constant p I m t
  /-- The write barrier is off. -/
  barrier : Span (Seen p I) btcdRV64Barrier 4 ∧ readLE m btcdRV64Barrier 4 = 0
  /-- The pointer to the opcode table. -/
  slot : Span (Seen p I) btcdRV64Slot 8
  /-- The opcode table. -/
  records : Span (Seen p I) btcdRV64OpcodesBase (256 * 32)
  /-- The table of success opcodes. -/
  hits : Span (Seen p I) btcdRV64SuccessBase 256
  /-- The opcode tables hold their initial values. -/
  tables : LiveTables m btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase
  /-- The processor flag selects the scalar comparison. -/
  scalar : Seen p I vectorFlag ∧ m vectorFlag = 0
  /-- The code and constants of the hash call, of the secp256k1 package and of
  errors.As. -/
  images : ∀ F ∈ [S, V, E], ∀ x, F.image x → Seen p I x ∧ m x = F.bytes x

variable {p : Permissions} {S V E : Service} {I J : Word → Prop} {m heap : Memory}

/-- The facts depend only on the inputs, and more inputs do no harm. -/
theorem SignatureImage.steady (h : SignatureImage p S V E I m)
    (same : ∀ x, I x → J x ∧ heap x = m x) : SignatureImage p S V E J heap := by
  have each : ∀ x, Seen p I x → Seen p J x := fun x s => ⟨s.1, (same x s.2).1⟩
  have byte : ∀ x, Seen p I x → heap x = m x := fun x s => (same x s.2).2
  exact {
    texts := fun t mem => by
      obtain ⟨run, span, image⟩ := h.texts t mem
      exact ⟨run, span.mono fun x i => (same x i).1, fun i hi =>
        (same _ (span.2 i hi)).2.trans (image i hi)⟩
    datas := fun t mem => by
      obtain ⟨read, span, image⟩ := h.datas t mem
      exact ⟨read, span.mono fun x i => (same x i).1, fun i hi =>
        (same _ (span.2 i hi)).2.trans (image i hi)⟩
    barrier := ⟨h.barrier.1.mono each,
      (Spend.TxRead.Spans.keep byte h.barrier.1).trans h.barrier.2⟩
    slot := h.slot.mono each
    records := h.records.mono each
    hits := h.hits.mono each
    tables := Separators.tables_kept byte h.slot h.records h.hits h.tables
    scalar := ⟨each _ h.scalar.1, (byte _ h.scalar.1).trans h.scalar.2⟩
    images := fun F mem x one => ⟨each x (h.images F mem x one).1,
      (byte x (h.images F mem x one).1).trans (h.images F mem x one).2⟩ }

end BtcLean.Impl.ISA.RV64
