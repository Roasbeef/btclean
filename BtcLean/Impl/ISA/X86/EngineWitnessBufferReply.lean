import BtcLean.Impl.ISA.LegacyBuffer
import BtcLean.Impl.ISA.X86.EngineWitnessBufferSpace

/-!
  # Explicit ABI for the two legacy makeslice requests

  Checked claims:
  * The model accepts only a length-zero byte request on the
    supplied frame with the caller's actual link and no stack growth.
  * It clears exactly the requested capacity and allows arbitrary
    changes to the private stack below the pushed link.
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
open BtcLean.Impl.ISA.RV64.EngineWitness (low interval)
open BtcLean.Impl.ISA.RV64 (Span)

variable {x j l k g o : State} {sp ptr ra : Word} {n : Nat}

/-- A modeled runtime response for a bounded byte-slice request.
The actual capacity argument chooses the cleared range. -/
def bufferReply (sp ptr ra : Word) (scratch : Memory) (k : State) : Option State :=
  if k.pc = btcdAMD64MakeSliceBase ∧ k.regs 4 = sp ∧ readLE k.mem sp 8 = ra ∧
      k.regs 14 = 0x6000 ∧ (readLE k.mem (k.regs 14 + 16) 8).toNat < sp.toNat ∧
      k.regs 0 = btcdAMD64ByteTypeBase ∧ readLE k.mem (k.regs 0) 8 = 1 ∧
      readLE k.mem (k.regs 0 + 8) 8 = 0 ∧ k.regs 3 = 0 ∧
      (ptr = patternPtr ∧ 0 < (k.regs 1).toNat ∧ (k.regs 1).toNat ≤ 523 ∨
        ptr = deletedPtr ∧ (k.regs 1).toNat = 25) then
    some (resume k ptr (LegacyBuffer.clear (clobber k.mem scratch sp) ptr (k.regs 1)))
  else none

/-- The service returns a fresh zeroed byte buffer. It may use
all the stack below the link. All other caller bytes are protected. -/
structure BufferGrant (sp ptr ra : Word) (scratch : Memory) (k g : State) : Prop where
  /-- The model takes the actual request at the linked allocator. -/
  reply : bufferReply sp ptr ra scratch k = some g
  /-- The Go ABI restores BP, SP and the goroutine, preserving caller memory. -/
  caller : Next.Resumes (bufferKeep sp ptr) k g
  /-- The return target matches the saved link. -/
  pc : g.pc = ra
  /-- AX returns the allocated backing address. -/
  result : g.regs 0 = ptr
  /-- The required capacity is readable, writable, disjoint and aligned. -/
  fresh : Allocated permissions (bufferKeep sp ptr) sp ptr (k.regs 1).toNat
  /-- The entire requested capacity starts at zero. -/
  zero : ∀ a : Nat, a < (k.regs 1).toNat → g.mem (ptr + word a) = 0
  /-- Every mutable private stack byte is writable. -/
  stack : UserSpan permissions.writable 0x7000 (shaScratch sp)

/-- The byte result, the caller's frame and both disjointness
guarantees follow from this concrete reply for every scratch choice. -/
theorem grantBuffer (code : PatternCode k.mem)
    (pc : k.pc = btcdAMD64MakeSliceBase)
    (spilled : k.regs 4 = sp) (link : readLE k.mem sp 8 = ra)
    (thread : k.regs 14 = 0x6000) (guard : readLE k.mem (0x6000 + 16) 8 = 0x7000)
    (room : 0x7000 < sp.toNat) (frame : sp.toNat + 296 ≤ 0x9000)
    (typ : k.regs 0 = btcdAMD64ByteTypeBase) (len : k.regs 3 = 0)
    (cap : ptr = patternPtr ∧ 0 < (k.regs 1).toNat ∧ (k.regs 1).toNat ≤ 523 ∨
      ptr = deletedPtr ∧ (k.regs 1).toNat = 25)
    (scratch : Memory) : ∃ g, BufferGrant sp ptr ra scratch k g := by
  have fresh : Allocated permissions (bufferKeep sp ptr) sp ptr (k.regs 1).toNat := by
    apply bufferSpace frame
    exact cap.imp (fun h => ⟨h.1, h.2.2⟩) (fun h => ⟨h.1, h.2.le⟩)
  refine ⟨resume k ptr (LegacyBuffer.clear (clobber k.mem scratch sp) ptr (k.regs 1)), ?_,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩,
    (show readLE k.mem (k.regs 4) 8 = ra by rw [spilled, link]), rfl, fresh,
    fun a ha => LegacyBuffer.clear_byte a ha, writable (by decide) ?_⟩
  · unfold bufferReply
    exact ite_eq_left ⟨pc, spilled, link, thread, by rw [thread, guard]; exact room, typ,
      by rw [typ, code.info.byteSize], by rw [typ, code.info.bytePtrs], len, cap⟩
  · intro addr alive
    have away : ¬ (addr - ptr).toNat < (k.regs 1).toNat := by
      intro hit
      have here := fresh.1.2.2.2 (addr - ptr).toNat hit
      rw [BitVec.ofNat_toNat, BitVec.add_comm] at here
      change ¬bufferKeep sp ptr (addr - ptr + ptr) at here
      rw [BitVec.sub_add_cancel] at here
      exact here alive
    simp only [resume, LegacyBuffer.clear, LegacyBuffer.replace, ite_eq_right away,
      clobber, ite_eq_right (Nat.not_lt.mpr alive.2)]
  change 0x7000 + (sp.toNat - 0x7000) ≤ 0x9000
  omega

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
