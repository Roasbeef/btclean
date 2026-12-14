import BtcLean.Impl.ISA.RV64.StackCopyResume
import BtcLean.Impl.ISA.RV64.EvalPayloadBuffer

/-!
  # Allocating a larger RV64 stack array

  The old header array stays live through both allocations and the
  payload copy. The caller protects the individual payloads separately
  so that the old array can be released after relocation.

  Checked claims:
  * A full nonempty stack requests 48 bytes per previous element.
  * The old array, caller frame and insertion point survive the
    reached allocation. Its reply names a fresh aligned array.
-/

namespace BtcLean.Impl.ISA.RV64.StackCopy

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Eval.Payload (withBuffer bufferLive freshPrior)
open Eval.Numeric (ViaNew)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 8192

variable {p : Permissions} {live : Word → Prop} {response : State → Option State}
  {base sp guard canary old dest buf ptr : Word} {count n cap : Nat}
  {m heap : Memory} {r regs : Nat → Word} {s t : State} {bytes : List UInt8}

/-- The full stack, linked images, ABI frame and source vector for
a push that grows the backing allocation. The old array is separate
from the caller's retained ranges. -/
structure GrowthInputs (p : Permissions) (live : Word → Prop) (m : Memory) (r : Nat → Word)
    (base sp guard canary old : Word) (count : Nat) : Prop where
  /-- The helper image is executable outside the saved frame. -/
  code : Heap.Image live sp 112 m base coreRV64StackCopy
  /-- The mapped allocation and release entries share the helper's bias. -/
  alloc : Heap.Image live sp 112 m (base + 0x25ae10) coreRV64OperatorNew
  /-- The old stack is released at the mapped sized delete entry. -/
  release : Heap.Image live sp 112 m (base + 0x259900) coreRV64SizedDelete
  /-- The linked helper admits every instruction fetch. -/
  exec : TextAccess p base coreRV64StackCopy.size
  /-- The operator new entry is executable. -/
  entry : TextAccess p (base + 0x25ae10) coreRV64OperatorNew.size
  /-- The sized delete entry is executable. -/
  fetch : TextAccess p (base + 0x259900) coreRV64SizedDelete.size
  /-- The caller reserves the 112-byte frame and supplies an aligned link. -/
  caller : r 2 = sp + 112 ∧ r 1 &&& ~~~1 = r 1 ∧ sp.toNat % 16 = 0
  /-- The caller protects every spill and reload across the runtime calls. -/
  frame : Span live sp 112 ∧ Span p.readable sp 112 ∧ Span p.writable sp 112
  /-- The relocated guard pointer is readable through the first spills. -/
  cell : DataAccess p.readable (base + 0x70719a#64) 8 ∧
    readLE m (base + 0x70719a#64) 8 = guard ∧ DisjointRead sp 112 (base + 0x70719a#64) 8
  /-- The guard is live and disjoint from the two updated objects. -/
  key : Span live guard 8 ∧ DataAccess p.readable guard 8 ∧ readLE m guard 8 = canary ∧
    DisjointRead sp 112 guard 8 ∧ DisjointRead (r 10) 24 guard 8
  /-- The two size checks use the pinned reciprocal and maximum. -/
  inv : Text.Mapped (base + 0x2f6bca#64) coreRV64InverseThree m ∧
    DataAccess p.readable (base + 0x2f6bca#64) 8 ∧
    DisjointRead sp 112 (base + 0x2f6bca#64) coreRV64InverseThree.size
  /-- The capacity test reads the pinned maximum. -/
  maximum : Text.Mapped (base + 0x2f9a5a#64) coreRV64VectorMax m ∧
    DataAccess p.readable (base + 0x2f9a5a#64) 8 ∧
    DisjointRead sp 112 (base + 0x2f9a5a#64) coreRV64VectorMax.size
  /-- The end cursor calculation uses the pinned truncated reciprocal. -/
  overflow : Heap.Image live sp 112 m (base + 0x2f6bd2) coreRV64VectorOverflow ∧
    DataAccess p.readable (base + 0x2f6bd2) 8
  /-- The outer stack object can be read and updated. -/
  stackVec : Span live (r 10) 24 ∧ Span p.readable (r 10) 24 ∧ Span p.writable (r 10) 24 ∧
    (r 10).toNat % 8 = 0 ∧ DisjointRead sp 112 (r 10) 24
  /-- The data vector remains readable outside the frame and stack object. -/
  source : Span live (r 12) 24 ∧ Span p.readable (r 12) 24 ∧ (r 12).toNat % 8 = 0 ∧
    DisjointRead sp 112 (r 12) 24 ∧ DisjointRead (r 10) 24 (r 12) 24
  /-- All current slots are occupied and the insertion is at the end. -/
  full : Output.Header m (r 10) old (old + word (24 * count)) (old + word (24 * count)) ∧
    r 11 = old + word (24 * count)
  /-- The current array is a nonempty allocation separate from retained bytes. -/
  array : Heap.Fresh live p.readable p.writable 0 0 old (24 * count)
  /-- Script bounds the number of previous elements. -/
  depth : 0 < count ∧ count ≤ 1000

/-- Only a reached operator new request for the doubled array
needs a fresh result and an ABI response. -/
def GrowRuntime (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (base sp : Word) (count : Nat) (entry : State) : Prop :=
  ∀ call, CheckedTrace p entry call → call.pc = base + 0x25ae10 →
    Text.Mapped call.pc coreRV64OperatorNew call.mem →
    TextAccess p call.pc coreRV64OperatorNew.size → call.regs 2 = sp →
    sp.toNat % 16 = 0 → call.regs 1 = base + 446 → call.regs 10 = word (48 * count) →
    ∃ back, response call = some back ∧ GetOp.Resumes live call back ∧
      Heap.Fresh live p.readable p.writable 0 0 (back.regs 10) (48 * count)

/-- The checked full-stack prologue and first allocation retain the
old array, the caller saves and the insertion cursor. -/
theorem reserveArray (env : GrowthInputs p live m r base sp guard canary old count)
    (runtime : GrowRuntime p (withBuffer live old (24 * count)) response base sp count
      ⟨base, r, m⟩) :
    let protectedBytes := withBuffer live old (24 * count)
    ∃ regs heap,
      ViaNew p protectedBytes response (base + 0x25ae10) (base + 446) sp
        (word (48 * count)) (regs 10) ⟨base, r, m⟩ ⟨base + 446, regs, heap⟩ ∧
      Heap.Fresh protectedBytes p.readable p.writable 0 0 (regs 10) (48 * count) ∧
      Saved heap sp canary r ∧ Heap.Preserved protectedBytes sp 112 m heap ∧
      AcrossAt sp guard old (old + word (24 * count)) (word (2 * count)) (word (24 * count))
        r regs := by
  let protectedBytes := withBuffer live old (24 * count)
  have aligned : sp.toNat % 8 = 0 := by have := env.caller.2.2; omega
  obtain ⟨cell, ptr, cellSafe⟩ := env.cell
  obtain ⟨_, valid, value, guardSafe, _⟩ := env.key
  obtain ⟨_, sr, _, sa, gap⟩ := env.stackVec
  obtain ⟨inv, invRead, invGap⟩ := env.inv
  obtain ⟨maximum, maxRead, maxGap⟩ := env.maximum
  obtain ⟨⟨pc, rs, mem⟩, entry, dest, pending, frame, saved⟩ :=
    startFull env.depth.2 env.code.mapped env.code.apart env.frame.2.2 aligned env.caller.1
      sr sa env.full.1 gap env.full.2 inv invRead maximum maxRead invGap maxGap cell ptr cellSafe
      valid value guardSafe env.exec
  dsimp only at dest pending frame saved
  subst pc
  obtain ⟨call, run, target, link, size, last, cap, first, obj, point, offset, src, keep, same⟩ :=
    requestFull (entry.mapped env.code.mapped env.exec.2) pending env.depth.1 env.depth.2 env.exec
  have path : CheckedTrace p ⟨base, r, m⟩ call := entry.trans run
  have image : Text.Mapped call.pc coreRV64OperatorNew call.mem := by
    rw [target]
    exact path.mapped env.alloc.mapped env.entry.2
  have exec : TextAccess p call.pc coreRV64OperatorNew.size := target.symm ▸ env.entry
  obtain ⟨⟨addr, next, heap⟩, reply, resume, fresh⟩ :=
    runtime call path target image exec keep.1 env.caller.2.2 link size
  have back := resume.1.trans link
  dsimp only at back
  subst addr
  have before : Framed m call.mem sp 112 := same.symm ▸ frame
  have kept := (Heap.of_framed (live := protectedBytes) before).respond resume.2.2
  refine ⟨next, heap, ⟨call, _, path, target, image, exec, keep.1, link, size,
    reply, resume, rfl, .refl⟩, fresh, ?_, kept, ?_⟩
  · have words (off : Word) (hi : off.toNat + 8 ≤ 112) :
        readLE heap (sp + off) 8 = readLE mem (sp + off) 8 := by
      have area : Span live (sp + off) 8 := by simpa using env.frame.1.field off.toNat 8 hi
      exact (resume.2.2.read (area.mono (fun _ h => .inl h))).trans (by rw [same])
    simp (disch := decide) only [Saved, words]
    exact saved
  · have abi := resume.2.1
    dsimp only at abi
    simp (disch := decide) only [AcrossAt, Kept, abi]
    exact ⟨keep, last, cap, first, obj, point, offset, src⟩

end BtcLean.Impl.ISA.RV64.StackCopy
