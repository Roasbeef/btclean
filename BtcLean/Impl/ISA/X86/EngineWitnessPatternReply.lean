import BtcLean.Impl.ISA.Spend.SignatureCapacity
import BtcLean.Impl.ISA.X86.EngineWitnessBufferReply

/-!
  # The bounded allocation for a complete signature pattern

  Checked claims:
  * Every signature requests at most 523 bytes.
  * The explicit allocator returns to the selected writer with
    a fresh zeroed slice of exactly that capacity.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment old live window separate outside initial)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

open BtcLean.Impl.ISA.RV64.NewEngine (Loaded SliceAt)

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {v out : State} {m : Memory}

open BtcLean.Impl.Btcd.RiscV (storeLE readLE_store64)
open BtcLean.Impl.ISA.Scan (Framed)

open BtcLean.Impl.ISA.RV64.EngineWitness (prior priorSpan)

variable {z s t u w y result : State} {left right heap : Memory}

variable {body : TxBody} {input : TxIn}

variable {method : UInt8} {b d q r a c p e : State} {scratch temp : Memory}
open BtcLean.Impl.ISA.RV64.EngineWitness (low high interval)
open BtcLean.Impl.ISA.RV64 (Span)

variable {x j l k g o : State} {sp ptr ra : Word} {n : Nat}

/-- The linked request includes at least the one-byte header
and at most three header bytes above the 520-byte payload. -/
theorem PatternAllocation.size (request : PatternAllocation signature l k)
    (limit : signature.data.length ≤ 520) :
    (k.regs 1).toNat = (Script.pushEncoding signature.data).length ∧
    0 < (k.regs 1).toNat ∧ (k.regs 1).toNat ≤ 523 := by
  have high := Spend.signatureTotal limit
  have low : 0 < (Script.pushEncoding signature.data).length := by
    rw [Spend.signaturePush_length limit]
    split_ifs <;> omega
  rw [request.args.2.2, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact ⟨rfl, low, high⟩

/-- The reached pattern request has a bounded ABI response at the
selected continuation for every allowed lower-stack memory. -/
theorem PatternAllocation.grant (request : PatternAllocation signature l k)
    (saved : PatternSaved signature j k) (images : PatternCode k.mem)
    (scratch : Memory) :
    ∃ g, BufferGrant patternAllocSP patternPtr (patternLink signature.data.length) scratch k g := by
  obtain ⟨_, pos, bound⟩ := request.size saved.source.2.2.2.2
  exact grantBuffer images request.pc request.stack.1 saved.link request.stack.2.2.1
    saved.guard (by decide) (by decide) request.args.1 request.args.2.1
    (.inl ⟨rfl, pos, bound⟩) scratch

/-- The modeled return restores the caller's stack and exposes the
preserved bytes as a single property for later linked instructions. -/
theorem BufferGrant.keeps (answer : BufferGrant sp ptr ra scratch k g) :
    Keeps (bufferKeep sp ptr) k.mem g.mem :=
  answer.caller.2.2.2.2.2.2.2

/-- The fresh byte range keeps the mapped allocator, the original
byte descriptor and the remaining legacy helper images. -/
theorem PatternCode.after (code : PatternCode m)
    (keep : Core.Heap.Preserved live old 296 m heap) : PatternCode heap := by
  refine ⟨code.allocator.after keep, code.element.after keep, ?_,
    (fun index loc => (code.code index loc).after keep), code.sha256.after keep⟩
  obtain ⟨sz, zero, al, kind, elem, len, byte, ptrs, align, index⟩ := code.info
  constructor <;> rw [keep _ _ (high (by decide) (by decide))
    (separate (by decide) (by decide) (by decide))] <;> assumption

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
