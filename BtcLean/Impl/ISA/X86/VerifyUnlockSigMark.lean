import BtcLean.Impl.ISA.X86.VerifyUnlockSigBuilder
import BtcLean.Impl.ISA.X86.EvalSignatureValue

/-!
  # The original signature selects its first push byte

  The CHECKSIG helper and the builder have separate frames. The
  original stack holds both vectors outside these frames throughout
  the checked call to prevector insertion.

  Checked claims:
  * The actual script argument has zero inline length.
  * The measured signature length selects the correct linked call.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Core.StackItems (Items withRegion withItems prior)
open Core.SequencePool (reader payload headers)
open StackCopy (DataAllocation)
open BtcLean.Impl.ISA.TokenizerImages
open VerifyWitness (sp low)

set_option maxRecDepth 65536

variable {sig pk hash tail signature key : List UInt8} {tokens : List Script.Token}
  {m : Memory} {items : Items} {old stop ptr address : Word} {count : Nat} {v : State}

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span)
variable {array fresh : Word} {last ctor back call done ripemd fin result ended : State}
  {scratch heap : Memory} {r : Nat → Word} {a : Word} {n : Nat}

variable {checked next start entry w u out req alloc : State} {yes : Bool}

open Eval.Payload.Sequence (occupied)
open BtcLean.Impl.Btcd.RiscV (storeLE)
variable {t point sent target before s z : State}

open Eval.Signature

/-- The builder reserves 72 bytes below its own return link. -/
def builderSP : Word := helperSP - 80

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The checked blank stores force the inline case of CScript storage. -/
theorem AtSignatureBuilder.emptySize
    (h : AtSignatureBuilder hash signature key array ptr address v u entry s t) :
    readLE t.mem (t.regs 7 + 28) 4 = 0 := by
  rcases h.blank with ⟨size, _⟩ | ⟨_, ext⟩
  · exact size
  obtain ⟨_, _, _, _, builder⟩ := h.path.via
  obtain ⟨_, _, _, store⟩ := builder.stores
  rw [h.path.args.1, store, Eval.CheckSig.atBuilder, Eval.CheckSig.blank] at ext
  iterate 4 rw [DisjointRead.read_store (separate (by decide) (by decide) (by decide))] at ext
  rw [Scan.read_eight] at ext
  exact False.elim ((by decide : (0 : Word) ≠ helperSP + 80) ext)

/-- Both input pointers, the empty destination and the canary satisfy
the checked operator entry and all three length cases. -/
theorem AtSignatureBuilder.first
    (h : AtSignatureBuilder hash signature key array ptr address v u entry s t)
    (bound : signature.length ≤ 520) :
    ∃ z, CheckedTrace permissions t z ∧ AtInsert builderSP signature.length t z := by
  obtain ⟨vec, item, _⟩ := h.operands
  exact Eval.Signature.enter (data := ptr) (sp := builderSP) h.image h.exec h.pc h.top
    (writable (by decide) (by decide))
    (writable (by decide) (by decide)) (by simpa using vec.field 0 16 (by decide))
    item.1.1 item.1.2.1 bound (by rw [h.path.tls]; exact readable (by decide))
    (by rw [h.path.args.1]; exact readable (by decide)) h.emptySize
    (by
      rw [h.arg]
      have gap : DisjointRead builderSP 72 array (24 * 4) := h.stack.apart (held (by decide))
      simpa using gap.field 0 16 (by decide))
    (by rw [h.path.tls]; exact separate (by decide) (by decide) (by decide))
    (by rw [h.path.args.1]; exact separate (by decide) (by decide) (by decide))

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
