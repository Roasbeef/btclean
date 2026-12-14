import BtcLean.Impl.ISA.X86.EvalPayloadSpareBulk
import BtcLean.Impl.ISA.X86.EvalPayloadSparePublish
import BtcLean.Impl.ISA.X86.EvalPayloadSetup

/-!
  # Inputs for an in-place x86-64 stack append

  The array belongs to its own allocation. The live set includes the
  old payloads that callers need to retain, the reader, interpreter frame,
  main stack object and executable image. Both runtime responses must
  additionally preserve the entire array.

  Checked claims:
  * The append slot has write permission and avoids all earlier live regions.
  * The return link lies below the frame. The copy retains executable code.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Payload

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open StackCopy (DataAllocation)

set_option maxRecDepth 65536

variable {live : Word → Prop} {p : Permissions} {m : Memory}
  {base bias fn sp buf ptr array stack limit a : Word} {bytes : List UInt8}
  {d count cap n k : Nat} {s t u : State} {response : State → Option State}

/-- The full array joins the caller's live regions for both runtime calls. -/
abbrev spareLive (live : Word → Prop) (array : Word) (count : Nat) : Word → Prop :=
  withBuffer live array (24 * count)

/-- The reached append has a nonempty stack with room, an empty alternate
stack, and a reader vector whose actual capacity can exceed its length. -/
structure SpareInputs (p : Permissions) (live : Word → Prop) (m : Memory)
    (bias sp stack array buf : Word) (d count cap : Nat) (bytes : List UInt8) : Prop where
  /-- The caller supplies the pinned interpreter bytes. -/
  image : Mapped (bias + coreAMD64EvalScriptBase) coreAMD64EvalScript m
  /-- The linked interpreter is executable. -/
  exec : UserSpan p.executable (bias + coreAMD64EvalScriptBase) coreAMD64EvalScript.size
  /-- Runtime responses preserve the interpreter. -/
  text : Span live (bias + coreAMD64EvalScriptBase) coreAMD64EvalScript.size
  /-- The allocator entry matches the pinned image. -/
  alloc : Mapped (bias + coreAMD64OperatorNewBase) coreAMD64OperatorNew m
  /-- The allocator entry is executable. -/
  newExec : UserSpan p.executable (bias + coreAMD64OperatorNewBase) coreAMD64OperatorNew.size
  /-- The linked frame is readable, writable and live. -/
  frame : UserSpan p.readable sp 1848 ∧ UserSpan p.writable sp 1848 ∧ Span live sp 1848
  /-- The two calls share a readable and writable live return slot. -/
  link : UserSpan p.readable (sp - 8) 8 ∧ UserSpan p.writable (sp - 8) 8 ∧
    Span live (sp - 8) 8 ∧ (sp - 8).toNat % 16 = 8
  /-- The main stack object is external to the interpreter and the calls. -/
  object : UserSpan p.readable stack 24 ∧ UserSpan p.writable stack 24 ∧ Span live stack 24 ∧
    DisjointRead sp 1848 stack 24 ∧ DisjointRead (sp - 8) 8 stack 24
  /-- The frame stores the stack object. -/
  arg : readLE m (sp + 160#64) 8 = stack
  /-- The active push takes the branch with MINIMALDATA disabled. -/
  minimal : (readLE m (sp + 68#64) 4).truncate 32 = 0
  /-- Both alternate stack iterators are null. -/
  alt : readLE m (sp + 320#64) 8 = 0 ∧ readLE m (sp + 328#64) 8 = 0
  /-- The outer vector points at the represented depth and item capacity. -/
  head : Output.Header m stack array (array + word (24 * d)) (array + word (24 * count))
  /-- The array avoids all earlier live allocations. -/
  storage : DataAllocation live p array (24 * count)
  /-- The old stack is nonempty and within the consensus limit. -/
  depth : 0 < d ∧ d ≤ 1000
  /-- The array has at least one unused slot. -/
  room : d < count
  /-- The reader contains the payload for this step. -/
  reader : Output.Holds m (sp + 288#64) buf (buf + word cap) bytes
  /-- The reader owns enough space for a legal nonempty payload. -/
  size : 0 < bytes.length ∧ bytes.length ≤ 520 ∧ bytes.length ≤ cap
  /-- The complete reader buffer is live and separate from each mutable resource. -/
  source : UserSpan p.readable buf cap ∧ Span live buf cap ∧
    DisjointRead sp 1848 buf cap ∧ DisjointRead stack 24 buf cap ∧
    DisjointRead (sp - 8) 8 buf cap

/-- Only a reached allocation needs a reply. Only the bulk path needs
the loader binding and a finite memmove response. -/
def SpareRuntime (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (bias fn sp array : Word) (count n : Nat) (m : Memory) (start : State) : Prop :=
  StackCopy.AllocatorAt p (spareLive live array count) response
    (bias + coreAMD64StackCopyBase) (sp - 8) (bias + coreAMD64EvalScriptBase + 1094 + 730)
    n start ∧
  (1 < n → Memmove.Resolved p bias fn m ∧
    Span live (bias + coreAMD64MemmovePLTBase) coreAMD64MemmovePLT.size ∧
    Span live (bias + coreAMD64MemmoveSlot) 8 ∧
    DisjointRead (sp - 8) 8 (bias + coreAMD64MemmoveSlot) 8 ∧
    Memmove.Runtime p (spareLive live array count) fn response)

/-- The link immediately below the interpreter cannot overlap the frame. -/
theorem spareLink (sp : Word) : DisjointRead (sp - 8) 8 sp 1848 := by
  have h : DisjointRead (sp - 8 + 0#64) 8 (sp - 8 + 8#64) 1848 :=
    DisjointRead.atOffsets (sp - 8) (by decide)
  rw [BitVec.add_zero, show 8#64 = (8 : Word) by rfl, BitVec.sub_add_cancel] at h
  exact h

/-- The unused slot has space for all three words and excludes the earlier live bytes. -/
theorem SpareInputs.slot (env : SpareInputs p live m bias sp stack array buf d count cap bytes) :
    UserSpan p.writable (array + word (24 * d)) 24 ∧
    ∀ {a : Word} {k : Nat}, Span live a k →
      DisjointRead (array + word (24 * d)) 24 a k := by
  have := env.room
  exact ⟨env.storage.2.1.field (24 * d) 24 (by omega),
    fun h => (env.storage.apart h).storeField (24 * d) 24 (by omega)⟩

/-- Live executable bytes survive both forms of the checked transfer. -/
theorem SpareViaCopy.mapped {code : Array (BitVec 8)}
    (via : SpareViaCopy p live response base fn sp buf ptr n s t)
    (image : Mapped a code s.mem) (ex : UserSpan p.executable a code.size)
    (span : Span live a code.size) : Mapped a code t.mem := by
  unfold SpareViaCopy at via
  split at via
  · exact Eval.preserve via image ex
  obtain ⟨back, ⟨call, first, _, _, _, _, _, _, moved⟩, last⟩ := via
  exact Eval.preserve last (moved.1.2.2.2.2.mapped span (Eval.preserve first image ex)) ex

/-- After copying, checked instructions can finish the same push. -/
theorem SpareViaCopy.append (via : SpareViaCopy p live response base fn sp buf ptr n s t)
    (run : CheckedTrace p t u) : SpareViaCopy p live response base fn sp buf ptr n s u := by
  by_cases one : n = 1 <;> simp only [SpareViaCopy, one, ↓reduceIte] at via ⊢
  · exact via.trans run
  · obtain ⟨back, call, after⟩ := via
    exact ⟨back, call, after.trans run⟩

end BtcLean.Impl.ISA.X86.Eval.Payload
