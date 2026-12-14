import BtcLean.Impl.ISA.RV64.VerifySequencePoolService

/-!
  # The reader's pool allocator at every requested size

  The allocation contract quantifies over more sizes than a legal
  Script payload can use. Its prior capacity is legal on the linked
  loop. A single private fallback covers each larger ABI request.

  Checked claims:
  * The allocator and delete replies meet the full reader contract.
  * On each checked path the new address matches the requested capacity.
  * The reader leaves the payload allocation index unchanged.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySequencePool

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open StackItems (Items withItems)

open SequencePool
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.EvalImages
open VerifyWitness (allocate)
open Eval.Numeric (ViaNew)

variable {keep live : Word → Prop} {s t u : State} {top ptr link : Word}
  {d n count cap : Nat}

/-- A size in the allocation ABI survives conversion to a register. -/
theorem sizeWord (bound : n < 2 ^ 31) : (word n).toNat = n := by
  rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-- A reached reader allocation selects its slot by the requested size. -/
theorem readerReply (pc : s.pc = coreRV64OperatorNewBase) (ra : s.regs 1 = coreRV64GetOpBase + 318)
    (size : s.regs 10 = word n) (bound : n < 2 ^ 31) :
    respond s = some (allocate s (reader n)) := by
  rw [atNew pc, allocation, ra, size]
  simp only [sizeWord bound, ↓reduceIte]

/-- The reader accepts every growth request below the signed 32-bit
bound and releases its old buffer without modifying the new one. -/
theorem allocator (avoid : ∀ a : Word, keep a → a.toNat < 0x4400000)
    (small : cap ≤ 520) (top : Word) (start : State) :
    GetOp.Allocator respond keep permissions.readable permissions.writable
      coreRV64GetOpBase top (reader cap) cap start := by
  intro call _ pc _ _ ra n grow bound size
  refine ⟨_, readerReply pc ra size bound, VerifyPairExample.allocated ..,
    reader_fresh access avoid small grow bound, ?_⟩
  intro next _ _ site _ _ _ _ _
  exact ⟨_, atDelete site, ⟨rfl, fun _ _ => rfl, fun _ _ => rfl⟩, fun _ _ => rfl⟩

/-- At interpreter entry, the null reader can allocate in the pool. -/
theorem readerRuntime (low : Low live) (sp : Word) (start : State) :
    Eval.Payload.Runtime permissions live respond coreRV64EvalScriptBase sp start :=
  allocator (cap := 0) (fun a held => by have := low a held; omega) (by decide) _ _

/-- Every checked reader allocation returns its expected slot while
preserving the private payload index. -/
theorem readerAddress (h : ViaNew permissions keep respond coreRV64OperatorNewBase
    (coreRV64GetOpBase + 318) top (word n) ptr s t) (size : n ≤ 520) :
    ptr = reader n ∧ index t.mem = index s.mem := by
  obtain ⟨call, back, path, pc, _, _, _, ra, arg, reply, _, out, tail⟩ := h
  rw [readerReply pc ra arg (by omega)] at reply
  cases Option.some.inj reply
  have after := unchanged tail
  change index t.mem = index call.mem at after
  exact ⟨out.symm, after.trans (unchanged path)⟩

open Eval.Payload.Sequence in
/-- Every later growth request protects the prior payloads and array. -/
theorem nextReader {items : Items} (early : Earlier live items) (small : items.length ≤ 1000)
    (bound : count ≤ 2000) (legal : cap ≤ 520) (sp : Word) (start : State) (n : Nat) :
    ReaderHeap permissions (protect live items (headers count) count) respond
      coreRV64EvalScriptBase sp (reader cap) cap n start :=
  fun _ _ _ _ => allocator (early.belowReader small bound) legal _ _

end BtcLean.Impl.ISA.RV64.VerifySequencePool
