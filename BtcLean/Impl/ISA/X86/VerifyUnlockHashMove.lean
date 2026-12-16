import BtcLean.Impl.ISA.X86.VerifyUnlockHashStub

/-!
  # The x86-64 transfer of the computed hash

  The actual import stub jumps to its resolved target. The response
  copies from the live local allocation into the retired key slot,
  with prior payloads, array and interpreter frame protected.

  Checked claims:
  * The same 20 digest bytes reach the payload via memmove.
  * The copy returns the destination at +3032 with an empty header.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Core.SplitScript (src)
open Core.SequencePool (headers Earlier)
open Core.StackItems (withItems Items)
open VerifyWitness (sp low)

set_option maxRecDepth 65536

variable {sig pk hash tail signature key : List UInt8} {tokens : List Script.Token}
  {m : Memory} {items : Items} {old stop ptr address : Word} {count : Nat} {v : State}

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span)
open Core.SequencePool (reader)
open Scan (Framed)

variable {array fresh : Word} {last ctor back call out done : State} {heap scratch : Memory}

variable {ripemd fin wrote result : State}

open BtcLean.Impl.ISA.TokenizerImages
open Core.SequencePool (payload)
open Core.StackItems (withRegion)

variable {returned alloc request stub copied ended : State} {r : Nat → Word}

open BtcLean.Impl.Btcd.RiscV (storeLE)
open Core.StackItems

/-- The caller's live low memory is retained alongside the two
surviving payloads, local digest and full stack array. -/
theorem survivorSpan {a : Word} {n : Nat} (low : Span live a n) :
    Span (survivors signature key ptr address array) a n :=
  low.mono fun _ hx => .inl (.inl (.inl hx))

/-- The stub call leaves all reads outside the new slot and link intact. -/
theorem AtTransfer.frame (h : AtTransfer array fresh alloc stub) :
    SlotFrame array alloc.mem stub.mem := by
  intro a n low slot
  rw [h.mem, low.read_store]
  exact Eval.Payload.sparePrepared_frame _ _ _ _ _ _ slot

/-- The resolved bulk transfer has an actual library response,
preserved registers, and copied bytes at the destination. -/
structure Transferred (signature key : List UInt8) (ptr address array fresh : Word)
    (stub copied : State) : Prop where
  /-- The linked import and in-memory slot select the reached response. -/
  via : Memmove.Via permissions (survivors signature key ptr address array) respond move
    (coreAMD64EvalScriptBase + 3032) (sp - 8) (reader 20) fresh 20 stub copied
  /-- The caller link, callee-saved registers and protected bytes are intact. -/
  abi : GetOp.Resumes (survivors signature key ptr address array) stub copied
  /-- The service resumes at the actual return site. -/
  pc : copied.pc = coreAMD64EvalScriptBase + 3032
  /-- The copying service returned the destination with DF clear. -/
  value : copied.regs 0 = fresh ∧ copied.directionFlag = false
  /-- The client reloads its stack pointer, saved arguments and local vector. -/
  saved : copied.regs 4 = sp ∧ copied.regs 5 = sp + 1840 ∧
    copied.regs 3 = array + 48#64 ∧ copied.regs 13 = reader 20 ∧ copied.regs 14 = 20 ∧
    copied.fsBase = 0x6000
  /-- The empty header has the exact new capacity before publication. -/
  header : Core.Output.Header copied.mem (array + 48#64) fresh fresh (fresh + 20#64)
  /-- The computed digest is present at the actual new destination. -/
  digest : ∀ i (hi : i < (Hash160.hash160 key).length),
    copied.mem (fresh + word i) = (Hash160.hash160 key)[i].toBitVec
  /-- The same code and loader are still available. -/
  code : Mapped coreAMD64EvalScriptBase coreAMD64EvalScript copied.mem
  /-- Copying leaves the allocation counter unchanged. -/
  supply : Supply copied.mem 3

/-- Returning from the resolved copy service clears the direction flag. -/
theorem afterMove {n : Nat} {link stack src : Word} {keep : Word → Prop}
    (via : Memmove.Via permissions keep respond move link stack src fresh n stub copied) :
    copied.directionFlag = false := by
  obtain ⟨s, _, ⟨pc, _⟩, _, _, _, _, reply, _⟩ := via
  have step : respond s = some (copy s) := by
    simp only [respond, pc]
    rfl
  rw [step, Option.some.injEq] at reply
  subst copied
  exact (VerifyWitness.resume_direction s (s.regs 7)).1

/-- The new 20-byte payload receives HASH160 of the original key
through the linked import, with the return pointer and upper bound
needed for the next publication. -/
theorem AtTransfer.moveHash
    (h : AtTransfer array fresh alloc stub)
    (base : Removed hash signature key ptr address array fresh call result returned)
    (recall : Recycled signature key ptr address array fresh returned request alloc) :
    ∃ copied, Transferred signature key ptr address array fresh stub copied := by
  let keep := survivors signature key ptr address array
  have source : Span keep (reader 20) 20 :=
    (regionSpan live (by decide : (reader 20).toNat + 20 ≤ 2 ^ 64)).mono
      fun _ hx => .inl (.inl hx)
  obtain ⟨top, align, _, read, ret, valid, _⟩ := h.entry
  obtain ⟨dst, src, len⟩ := h.args
  obtain ⟨bp, _, slot, temp, size, tls⟩ := h.saved
  have loaded := recall.supply.path h.path
  obtain ⟨s, via, moved⟩ :=
    Memmove.invoke (r := stub.regs) (f := stub.flags) (fs := stub.fsBase)
      loaded.2 (library keep) align read (by rw [top]; exact survivorSpan (held (by decide)))
      (by rw [ret]; exact valid) (n := 20) len (by decide) (by decide)
      (by rw [src]; exact readable (by decide)) (by rw [src]; exact source)
      (by rw [dst]; exact recall.space.2.1) (by rw [dst]; exact recall.space.1.2.2)
  have same : (⟨0 + coreAMD64MemmovePLTBase, stub.regs, stub.flags, stub.mem, stub.fsBase⟩ :
      State) = stub := by rw [← h.pc]
  rw [same, ret, top, src, dst] at via
  rw [same] at moved
  obtain ⟨abi, val, bytes⟩ := moved
  obtain ⟨_, _, _, _, exit, _⟩ := base.control
  refine ⟨s, via, abi, abi.1.trans ret, ⟨val.trans dst, afterMove via⟩,
    ⟨by rw [abi.2.1, top]; rfl, (abi.2.2.2.1 5 (by decide)).trans bp,
      (abi.2.2.2.1 3 (by decide)).trans slot, (abi.2.2.2.1 13 (by decide)).trans temp,
      (abi.2.2.2.1 14 (by decide)).trans size, abi.2.2.1.trans tls⟩, ?_, ?_,
    abi.2.2.2.2.mapped (survivorSpan (held (by decide +kernel)))
      (Eval.preserve h.path recall.image exit.exec), loaded.moved via⟩
  · have arr : Span keep array 96 := regionSpan _ (by rw [base.release.slots]; decide)
    have sep : DisjointRead (sp - 8) 8 (array + 48#64) 24 :=
      (base.stack.apart (held (by decide))).field 48 24 (by decide)
    refine (Eval.Payload.spareInitial alloc.mem (array + 48#64) fresh 20).after ?_
    intro i hi
    rw [abi.2.2.2.2.read ((arr.field 48 24 (by decide)).field i 8 hi), h.mem]
    exact (sep.field i 8 hi).read_store ..
  have digest := h.frame.digest base.release.slots
    (recall.frame.digest base.release.slots base.digest)
  intro i hi
  rw [dst, src] at bytes
  exact (bytes i (hi.trans_le (Hash160.hash160_length key).le)).trans (digest.2 i hi)

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
