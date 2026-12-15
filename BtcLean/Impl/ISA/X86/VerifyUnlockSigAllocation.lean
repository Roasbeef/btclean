import BtcLean.Impl.ISA.X86.VerifyUnlockSigRequest

/-!
  # The external signature buffer in the fixed pool

    The allocator service handles one entry from the first change of
  capacity. Its argument comes from the reached instruction path.
  The fresh region starts above the live caller, payloads, four stack
  slots and reader. Returning the pointer leaves the bytes unspecified.

  Checked claims:
  * The reached call selects a concrete aligned allocation.
  * The SysV reply preserves the live memory, stack and direction.
  * The requested extent stays below the pool's bookkeeping word.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open VerifyWitness (sp)
open Eval.Signature
open BtcLean.Impl.Btcd.RiscV (storeLE)
open BtcLean.Impl.ISA.RV64 (Span)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {m : Memory} {ptr address array : Word}
  {v u entry s t z stub back done out : State}

open Eval.InlineInsert

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
variable {y x : State} {n : Nat} {link slot src dst : Word}

open Core.SequencePool (signatureBuffer Earlier headers reader)
open Core.StackItems (withRegion withItems)
open GetOp (UserPermit)
variable {atPLT returned last : State}

/-- The reader, all four physical slots and both payloads remain live
along with the original caller while the signature script is built. -/
def signatureLive (array ptr address : Word) (signature key : List UInt8) : Word → Prop :=
  withRegion (withRegion (withItems live [(ptr, signature), (address, key)]) array 96)
    (reader 20) 20

/-- The one successful allocator reply is limited to the reached import,
the helper's actual link and the range of supported first requests. -/
def signatureMalloc (s : State) : Option State :=
  if s.pc = mallocPC ∧ readLE s.mem (s.regs 4) 8 = coreAMD64PrevectorChangeBase + 128 ∧
      43 ≤ (s.regs 7).toNat ∧ (s.regs 7).toNat ≤ 784 then
    some (VerifyWitness.resume s signatureBuffer)
  else none

/-- A reply to this exact request supplies fresh space for the entire
requested capacity while preserving all of the caller's live data. -/
structure Allocated (array ptr address : Word) (signature key : List UInt8)
    (atPLT returned : State) : Prop where
  /-- The resolved service produced this response. -/
  reply : signatureMalloc { atPLT with pc := mallocPC } = some returned
  /-- The response respects the callee-save and return convention. -/
  abi : GetOp.Resumes (fun _ => True) { atPLT with pc := mallocPC } returned
  /-- DF is clear at the continuation. -/
  direction : returned.directionFlag = false
  /-- The concrete service leaves the original memory unchanged. -/
  mem : returned.mem = atPLT.mem
  /-- RAX addresses the separately reserved buffer. -/
  pointer : returned.regs 0 = signatureBuffer
  /-- The exact RDI-sized allocation is accessible, aligned and fresh. -/
  fresh : Core.Heap.Fresh (signatureLive array ptr address signature key)
    (UserPermit permissions.readable) (UserPermit permissions.writable)
    0 0 signatureBuffer (atPLT.regs 7).toNat
  /-- The new space does not overlap the private bookkeeping word. -/
  bookkeeping : DisjointRead signatureBuffer (atPLT.regs 7).toNat tag 8

/-- The reached first allocation needs no additional allocator premise
when the original items and slot array occupy their existing pool ranges. -/
theorem ResizeEntry.allocate (h : ResizeEntry signature stub atPLT)
    (earlier : Earlier live [(ptr, signature), (address, key)]) (slots : array = headers 4)
    (large : 27 < signature.length) (limit : signature.length ≤ 520) :
    ∃ returned, Allocated array ptr address signature key atPLT returned := by
  have need := (Spend.signatureGrowth limit).2 large
  have total := Spend.signatureTotal limit
  obtain ⟨lo, hi, _⟩ := Spend.signatureCapacity_bounds need total
  have amount : (atPLT.regs 7).toNat =
      Spend.signatureCapacity (Script.pushEncoding signature).length := by
    rw [h.request.count, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  let call := { atPLT with pc := mallocPC }
  refine ⟨VerifyWitness.resume call signatureBuffer, ?_, VerifyWitness.resume_abi _ _ _,
    (VerifyWitness.resume_direction _ _).1, rfl, rfl, ?_, ?_⟩
  · exact ite_eq_left ⟨rfl, h.link.2.1, amount.symm ▸ lo, amount.symm ▸ hi⟩
  · rw [amount, slots]
    apply Core.SequencePool.signatureFresh access need total
    rintro a (old | buffer)
    · exact (earlier.belowReader (by simp) (count := 4) (by decide) a old).trans (by decide)
    exact (Core.SequencePool.in_reader (cap := 20) (by decide) buffer).2.trans (by decide)
  rw [amount]
  exact fun i hit => le_trans hi (separate (n := 784) (by decide) (by decide) (by decide) i hit)

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
