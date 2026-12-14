import BtcLean.Impl.ISA.X86.EvalDupInvoke

/-!
  # Checked x86-64 OP_DUP vector growth

  The linked helper receives the temporary as its source. It must
  protect those bytes as well as the first payload and the caller
  while replacing the old array.

  Checked claims:
  * The reached full-stack call satisfies the helper's layout
    and live-memory requirements.
  * The helper returns after its two allocations, the physical
    relocation and the sized release of the old array.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Dup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {count : Nat} {p : Permissions} {m heap out : Memory} {r regs : Nat → Word} {f : Flags}
  {base bias fn sp low fs err ret data stop canary old ptr buf array fresh : Word}
  {live : Word → Prop} {response : State → Option State} {s t u : State}
  {bytes : List UInt8} {n : Nat}

variable {stack script a : Word} {k : Nat} {start mid moved back : State}

open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.SpendImages
open StackCopy (DataAllocation beforeMove)
open Payload (above textAway linkAt)
open Payload.Sequence (spareKept keepSpan)

open Payload (SpareKept spareLink bufferLive)

open Payload (withBuffer FullCalls)
open StackCopy (GrowthInputs GrowthRuntime GrowRelease bothArrays afterMove)

/-- The old array remains separate from both the inherited data and
the source of this growth. The linked helper may release that array. -/
theorem Source.growth (env : Source p live m bias sp low fs canary stack old buf bytes count)
    (alloc : DataAllocation (beforeMove live old count) p ptr bytes.length)
    (call : AtGrowth bias sp fs stack script (lastSlot old count) t)
    (kept : Before live sp old m t.mem count) :
    GrowthInputs p (withBuffer live ptr bytes.length) t.mem t.regs
      bias low fs canary old count := by
  obtain ⟨_, _, top, _, _, dst, last, src, link⟩ := call
  have head := (env.stackAt kept).2
  rw [slotEnd old env.depth.1] at head last
  have h := env.caller
  have key := env.stable kept h.key.1 (h.key.2.2.2.1.storeField 16 120 (by decide))
    (env.frame.2.2.2.2.storeField 736 24 (by decide))
  have sub (x : Word) (hx : live x) : withBuffer live ptr bytes.length x := .inl hx
  refine ⟨?_, ?_, ?_, ?_, ⟨by rw [dst]; exact head, last⟩,
    StackItems.extendFresh env.storage (alloc.apart (bufferLive env.storage)), env.depth⟩
  · rw [top, dst, BitVec.sub_add_cancel]
    exact { h with
      frame := h.frame.mono sub
      code := ⟨h.code.span.mono sub, h.code.apart, env.mapped kept h.code.mapped h.exec h.code.span⟩
      alloc := ⟨h.alloc.span.mono sub, h.alloc.apart,
        env.mapped kept h.alloc.mapped h.entry h.alloc.span⟩
      key := ⟨h.key.1.mono sub, h.key.2.1, key.trans h.key.2.2.1, h.key.2.2.2⟩
      output := ⟨h.output.1.mono sub, h.output.2⟩ }
  · rw [top, link, site, BitVec.add_assoc]
    exact (env.exec.2 6875 (by decide +kernel)).1
  · obtain ⟨span, image, ex⟩ := env.release
    exact ⟨span.mono sub, env.mapped kept image ex span, ex⟩
  · rw [src, dst]
    exact ⟨env.temporary.1.mono sub, Spend.xSlot env.frame.1 (by decide),
      ((above h.depth).storeField 16 112 (by decide)).field 736 24 (by decide),
      env.frame.2.2.2.1.field 736 24 (by decide)⟩

/-- Only an actually reached growth call requires its runtime
responses. The first allocation and both transfer paths precede it. -/
def Grow (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (bias fn sp low fs stack old buf : Word) (n : Nat) (s : State) (count : Nat := 1) : Prop :=
  ∀ ptr t, ViaTemporary p live response bias fn sp old buf ptr n s t count →
    DataAllocation (beforeMove live old count) p ptr n →
    AtGrowth bias sp fs stack (s.regs 12) (lastSlot old count) t →
    GrowthRuntime p (beforeMove (withBuffer live ptr n) old count) response bias fn (low + 16)
      count n t ∧ GrowRelease p (withBuffer live ptr n) response (bias + coreAMD64StackCopyBase)
        fn (low + 16) old ptr count n t

/-- The checked full-stack call returns with a doubled header
array and a new payload copied from the temporary. -/
theorem grow (env : Source p live m bias sp low fs canary stack old buf bytes count)
    (path : ViaTemporary p live response bias fn sp old buf ptr bytes.length s t count)
    (alloc : DataAllocation (beforeMove live old count) p ptr bytes.length)
    (call : AtGrowth bias sp fs stack (s.regs 12) (lastSlot old count) t)
    (kept : Before live sp old m t.mem count)
    (payload : Output.Holds t.mem (sp + 736#64) ptr (ptr + word bytes.length) bytes)
    (runtime : Grow p live response bias fn sp low fs stack old buf bytes.length s count) :
    let more := withBuffer live ptr bytes.length
    ∃ array fresh u,
      FullCalls p more response bias fn low old array ptr fresh count bytes.length t u ∧
      DataAllocation (beforeMove more old count) p array (48 * count) ∧
      DataAllocation (bothArrays more old array count) p fresh bytes.length ∧
      Span (fun x => ¬afterMove more array fresh count bytes.length x) old (24 * count) ∧
      StackCopy.Appended more t.regs (low + 16) fs old array fresh count t.mem bytes u := by
  have setup := env.growth alloc call kept
  obtain ⟨growth, release⟩ := runtime ptr t path alloc call
  obtain ⟨pc, regs, flags, heap, seg⟩ := t
  obtain ⟨dest, tls, _, _, _, _, _, src, _⟩ := call
  dsimp only at dest tls src setup growth release
  subst pc seg
  have fresh : DataAllocation live p ptr bytes.length :=
    StackItems.restrictFresh alloc (fun _ h => .inl h)
  have gap := (fresh.apart env.caller.frame).flip
  obtain ⟨array, result, moved, back, via, here, slots, data, free, deleted,
      before, u, trace, ret, step, post⟩ :=
    StackCopy.returns_growth (f := flags) setup (by rw [src]; exact payload)
      (bufferLive fresh) fresh.1.2.1 (Output.narrow gap (by decide))
      env.size.1 env.size.2 growth release
  exact ⟨array, result, u, ⟨moved, back, before, via, here, deleted, trace, ret, step⟩,
    slots, data, free, post⟩

end BtcLean.Impl.ISA.X86.Eval.Dup
