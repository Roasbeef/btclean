import BtcLean.Impl.ISA.X86.VerifyZeroKeyDispatch
import BtcLean.Impl.ISA.X86.VerifyNullReserve

/-!
  # The saved signature and empty key during x86-64 OP_DUP

  The second interpreter may resize its active array. Include the
  backup interval among its protected bytes, even on the branch
  where the verifier left the saved header empty.

  Checked claims:
  * A write that preserves this region keeps the complete saved stack.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Core
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {second : Bool} {b c s t u v : State} {ptr : Word} {n : Nat}

open StackItems (withItems withRegion Backed)
open Core.SequencePool (Earlier)

variable {flags : Script.Flags} {signature : List UInt8} {address : Word}
  {m out : Memory} {items : StackItems.Items}

private theorem inside {x : Word} (hx : ¬occupied vector x) : (x - vector).toNat < 4096 := by
  rw [BitVec.toNat_sub]
  change ¬(x.toNat < 0x4580000 ∨ 0x4581000 ≤ x.toNat) at hx
  change (2 ^ 64 - 0x4580000 + x.toNat) % 2 ^ 64 < 4096
  omega

/-- The saved ownership proof bounds the copied signature within the backup
interval. Preserving reads there keeps both represented items. -/
theorem ZeroKeyStored.preserve (h : ZeroKeyStored m signature)
    (keep : ∀ a k, Span reserved a k →
      (∀ b j, Span live b j → DisjointRead b j a k) →
      readLE out a k = readLE m a k) : ZeroKeyStored out signature := by
  obtain ⟨contents, own, slots⟩ := h
  have area : Span reserved vector 4096 := StackItems.regionSpan live (by decide)
  refine ⟨contents.after (StackItems.headersOfReads ?_) ?_, own, slots⟩
  · intro i k hi
    have le : i + k ≤ 48 := hi
    exact keep _ _ (area.field i k (by omega)) fun _ _ span =>
      (slots.apart (StackItems.prior _ (initial span))).flip.field i k hi
  intro a bytes member i hi
  have alloc := own.fresh member (by omega)
  have span : Span reserved a bytes.length :=
    alloc.1.2.2.mono fun _ h => .inr (inside h)
  have eq := keep _ _ (span.field i 1 (by omega)) fun _ _ low =>
    (alloc.apart (initial low)).flip.field i 1 (by omega)
  rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte] at eq
  simpa [word, BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
