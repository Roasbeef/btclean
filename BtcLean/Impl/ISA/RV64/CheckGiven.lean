import BtcLean.Impl.ISA.RV64.HashService
import BtcLean.Impl.ISA.RV64.LegacyEnv
import BtcLean.Impl.ISA.RV64.MultisigBase
import BtcLean.Impl.ISA.RV64.OpCheckSigCall
import BtcLean.Impl.ISA.RV64.SeparatorSite
import BtcLean.Impl.ISA.RV64.SigCacheAllowed
import BtcLean.Impl.ISA.Spend.BodyRanges
import BtcLean.Script.Spend.SpendContext

/-!
  # What btcd's RV64 signature opcodes need from the script loop

  OP_CHECKSIG and OP_CHECKMULTISIG read the transaction in the engine, linked
  code, type descriptors and opcode tables. No opcode changes them. The loop
  carries these facts as one condition on its inputs.

  Checked claims:
  * The facts depend only on the inputs, and more inputs do no harm.
-/

namespace BtcLean.Impl.ISA.RV64

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Multisig (Seen)
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.RV64.Execute (vectorFlag)
open BtcLean.Impl.ISA.Spend.TxRead (Spans Aligned Sized)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word LiveTables)
open BtcLean.Script (SpendContext)

/-- The premises of both signature opcodes for the inputs `I` with the values of
`m`. The engine is at `vm`, and the opcodes check the input `index`. -/
structure CheckGiven (p : Permissions) (S V E : Service) (ctx : SpendContext) (vm : Word)
    (index : Nat) (I : Word → Prop) (m : Memory) : Prop where
  /-- The code. -/
  texts : ∀ t ∈ Multisig.texts ++ OpCheckSig.texts, Linked p I m t
  /-- The type descriptors and constants. -/
  datas : ∀ t ∈ (btcdRV64ScriptErrorPointerTypeBase, btcdRV64ScriptErrorPointerType) ::
    Multisig.datas, Constant p I m t
  /-- The write barrier is off. -/
  barrier : Span (Seen p I) btcdRV64Barrier 4 ∧ readLE m btcdRV64Barrier 4 = 0
  /-- Its flag lies outside the engine. -/
  apart : DisjointRead vm 440 btcdRV64Barrier 4
  /-- The signature cache is one that the check allows for the readable inputs. -/
  cache : SigCache.Allowed p V.allows (Seen p I) m (readLE m (vm + 88) 8)
  /-- The signed input. -/
  index : readLE m (vm + 72) 8 = word index ∧ ctx.index = index ∧
    index < Spend.TxRead.count m (vm + 8 + 8)
  /-- The transaction inside the engine. -/
  tx : Spans (Seen p I) m (vm + 8)
  /-- Its parts are aligned. -/
  lined : Aligned m (vm + 8)
  /-- Its scripts fit their capacities, and it is shorter than 1 GiB. -/
  sized : Sized m (vm + 8)
  /-- It is the transaction of the Script rule. -/
  body : ctx.tx.body = Spend.TxRead.body m (vm + 8)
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
  /-- The slot of the signature cache and the signed index are inputs. -/
  own : Span I (vm + 72) 8 ∧ Span I (vm + 88) 8

variable {p : Permissions} {S V E : Service} {ctx : SpendContext} {vm : Word} {index : Nat}
  {I J : Word → Prop} {m heap : Memory}

/-- The facts depend only on the inputs, and more inputs do no harm. -/
theorem CheckGiven.steady (h : CheckGiven p S V E ctx vm index I m)
    (same : ∀ x, I x → J x ∧ heap x = m x) : CheckGiven p S V E ctx vm index J heap := by
  have each : ∀ x, Seen p I x → Seen p J x := fun x s => ⟨s.1, (same x s.2).1⟩
  have byte : ∀ x, Seen p I x → heap x = m x := fun x s => (same x s.2).2
  have wide {b : Word} {n : Nat} (s : Span (Seen p I) b n) : Span (Seen p J) b n := s.mono each
  have read {b : Word} {n : Nat} (s : Span I b n) : readLE heap b n = readLE m b n :=
    Spend.TxRead.Spans.keep (P := I) (fun x mem => (same x mem).2) s
  have seen {b : Word} {n : Nat} (s : Span (Seen p I) b n) : readLE heap b n = readLE m b n :=
    Spend.TxRead.Spans.keep byte s
  have count : Spend.TxRead.count heap (vm + 8 + 8) = Spend.TxRead.count m (vm + 8 + 8) := by
    rw [Spend.TxRead.count, Spend.TxRead.count, BitVec.add_assoc]
    exact congrArg _ (seen (h.tx.header.field 16 8 (by decide)))
  exact {
    texts := fun t mem => by
      obtain ⟨run, span, image⟩ := h.texts t mem
      exact ⟨run, span.mono fun x i => (same x i).1, fun i hi =>
        (same _ (span.2 i hi)).2.trans (image i hi)⟩
    datas := fun t mem => by
      obtain ⟨read, span, image⟩ := h.datas t mem
      exact ⟨read, span.mono fun x i => (same x i).1, fun i hi =>
        (same _ (span.2 i hi)).2.trans (image i hi)⟩
    barrier := ⟨wide h.barrier.1, (seen h.barrier.1).trans h.barrier.2⟩
    apart := h.apart
    cache := by
      rw [show readLE heap (vm + 88) 8 = _ from read h.own.2]
      exact h.cache.now (fun x i => ⟨i.1, (same x i.2).1⟩) fun x i => (same x i.2).2
    index := ⟨(read h.own.1).trans h.index.1, h.index.2.1, count.symm ▸ h.index.2.2⟩
    tx := Legacy.spans_mono each (h.tx.kept byte)
    lined := Legacy.aligned_after byte h.tx h.lined
    sized := h.sized.kept byte h.tx
    body := h.body.trans (h.tx.body byte).symm
    slot := wide h.slot
    records := wide h.records
    hits := wide h.hits
    tables := Separators.tables_kept byte h.slot h.records h.hits h.tables
    scalar := ⟨each _ h.scalar.1, (byte _ h.scalar.1).trans h.scalar.2⟩
    images := fun F mem x one => ⟨each x (h.images F mem x one).1,
      (byte x (h.images F mem x one).1).trans (h.images F mem x one).2⟩
    own := ⟨h.own.1.mono fun x i => (same x i).1, h.own.2.mono fun x i => (same x i).1⟩ }

end BtcLean.Impl.ISA.RV64
