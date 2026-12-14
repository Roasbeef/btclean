import BtcLean.Impl.ISA.X86.StackCopyResume

/-!
  # The full x86-64 stack at the copy-helper entry

  The interpreter's existing frame and image layout cover both
  capacity branches. The growing case additionally needs the old
  array and the sized delete symbol.

  Checked claims:
  * A full stack of one to 1,000 items triggers the checked growth path.
  * The old allocation remains live up to the release.
-/
namespace BtcLean.Impl.ISA.X86.StackCopy

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Scan (Framed)
open Eval.Payload (GrowthRequest withBuffer bufferLive)
open Eval.Numeric (ViaNew)

set_option maxRecDepth 65536

variable {p : Permissions} {r regs : Nat → Word} {f : Flags} {m heap out : Memory}
  {base bias sp fs canary fresh ptr buf fn beginPtr array limit : Word} {n count : Nat}
  {live : Word → Prop} {response : State → Option State} {s t u : State}
  {bytes : List UInt8}

variable {low old : Word}

/-- The earlier headers stay protected until the relocation ends. -/
abbrev beforeMove (live : Word → Prop) (old : Word) (count : Nat) :=
  withBuffer live old (24 * count)

/-- Both arrays are protected while allocating and copying the new item. -/
abbrev bothArrays (live : Word → Prop) (old array : Word) (count : Nat) :=
  withBuffer (beforeMove live old count) array (48 * count)

/-- The full vector, caller ABI and pinned code for an insertion
at the end of a nonempty stack. The live set excludes the old array
and includes any old data that must survive its release. -/
structure GrowthInputs (p : Permissions) (live : Word → Prop) (m : Memory)
    (r : Nat → Word) (bias low fs canary old : Word) (count : Nat) : Prop where
  /-- The interpreter reserves 136 bytes including the helper frame and link. -/
  caller : Eval.Copy.Resources p live m (bias + coreAMD64EvalScriptBase + 1094)
    (r 4 + 8) low (r 7) fs canary
  /-- The incoming link is a canonical return address. -/
  link : (readLE m (r 4) 8).toNat < 2 ^ 47
  /-- The mapped sized delete shares the helper's load bias. -/
  release : Span live (bias + coreAMD64SizedDeleteBase) coreAMD64SizedDelete.size ∧
    Mapped (bias + coreAMD64SizedDeleteBase) coreAMD64SizedDelete m ∧
    UserSpan p.executable (bias + coreAMD64SizedDeleteBase) coreAMD64SizedDelete.size
  /-- The temporary vector is readable and disjoint from both writes. -/
  source : Span live (r 2) 24 ∧ UserSpan p.readable (r 2) 24 ∧
    DisjointRead (low + 16) 112 (r 2) 24 ∧ DisjointRead (r 7) 24 (r 2) 24
  /-- The insertion iterator is both the current end and the capacity end. -/
  full : Output.Header m (r 7) old (old + word (24 * count)) (old + word (24 * count)) ∧
    r 6 = old + word (24 * count)
  /-- The old array is separate from the caller's live data. -/
  array : DataAllocation live p old (24 * count)
  /-- The old length is positive and within the Script stack bound. -/
  depth : 0 < count ∧ count ≤ 1000

/-- The caller's frame places the incoming link immediately after
the copy helper's 112-byte frame. -/
theorem GrowthInputs.top (env : GrowthInputs p live m r bias low fs canary old count) :
    r 4 = low + 128#64 := by
  have atTop := congrArg (fun v => v - 8) env.caller.depth
  rw [BitVec.add_sub_cancel, BitVec.sub_eq_add_neg, BitVec.add_assoc] at atTop
  exact atTop

/-- No earlier live bytes have to be relinquished for the new allocations. -/
theorem beforeMove_prior {a : Word} {k : Nat} (span : Span live a k) :
    Span (beforeMove live old count) a k :=
  span.mono (fun _ h => .inl h)

/-- The linked entry, both reached allocations, payload transfer and
relocation loop leave the full series of old headers in the new array
and the exact new payload at its insertion position. -/
theorem toRelease
    (env : GrowthInputs p live m r bias low fs canary old count)
    (payload : Output.Holds m (r 2) buf limit bytes)
    (src : Span live buf bytes.length) (read : UserSpan p.readable buf bytes.length)
    (gap : DisjointRead (low + 16) 112 buf bytes.length)
    (pos : 0 < bytes.length) (bound : bytes.length ≤ 520)
    (runtime : GrowthRuntime p (beforeMove live old count) response bias fn (low + 16)
      count bytes.length ⟨bias + coreAMD64StackCopyBase, r, f, m, fs⟩) :
    let base := bias + coreAMD64StackCopyBase
    ∃ array ptr t,
      ViaGrowth p (beforeMove live old count) response base fn (low + 16) buf array ptr count
        bytes.length ⟨base, r, f, m, fs⟩ t ∧
      DataAllocation (beforeMove live old count) p array (48 * count) ∧
      DataAllocation (bothArrays live old array count) p ptr bytes.length ∧
      BeforeRelease (beforeMove live old count) base (low + 16) fs canary old array ptr
        count r m bytes t := by
  obtain ⟨s, path, req⟩ := Eval.Payload.requestGrowth (f := f) env.caller env.top
    env.depth.1 env.depth.2 env.full.1 env.full.2
  have image := env.caller.code
  have entry := env.caller.alloc
  have exec := env.caller.exec
  rw [Eval.Copy.copyLocation bias] at path req image entry exec
  have code : Heap.Image (beforeMove live old count) (low + 16) 112 m
      (bias + coreAMD64StackCopyBase) coreAMD64StackCopy :=
    ⟨beforeMove_prior image.span, image.apart, image.mapped⟩
  have alloc : Heap.Image (beforeMove live old count) (low + 16) 112 m
      (bias + coreAMD64StackCopyBase + 0x33d460) coreAMD64OperatorNew :=
    ⟨beforeMove_prior entry.span, entry.apart, entry.mapped⟩
  obtain ⟨source, access, safe, _⟩ := env.source
  exact fromRequest code alloc exec (beforeMove_prior env.caller.frame)
    (by simpa using env.caller.read.field 0 112 (by decide))
    (by simpa using env.caller.write.field 0 112 (by decide))
    (beforeMove_prior source) safe access payload (beforeMove_prior src) read gap
    (bufferLive env.array) (Output.narrow (env.array.apart env.caller.frame).flip (by decide))
    env.array.1.2.1 env.depth.1 env.depth.2 pos bound path req runtime

end BtcLean.Impl.ISA.X86.StackCopy
