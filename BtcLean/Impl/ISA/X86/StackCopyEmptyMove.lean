import BtcLean.Impl.ISA.X86.StackCopyEmptySlot
import BtcLean.Impl.ISA.X86.StackCopyAppended

/-!
  # Relocating x86-64 stack elements before an empty item

  Only the header array grows. The relocation loop copies each
  existing triple of pointers and leaves the new null triple intact.

  Checked claims:
  * The sole allocation requests twice the size of the old array.
  * At the release branch every earlier item retains its index.
-/

namespace BtcLean.Impl.ISA.X86.StackCopy

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open Eval.Payload (withBuffer bufferLive)
open Eval.Numeric (ViaNew)

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop} {response : State → Option State}
  {r : Nat → Word} {f : Flags} {m : Memory}
  {bias base sp low fs canary old array : Word} {count : Nat} {s t : State}

/-- A single call to operator new precedes the checked relocation. -/
def NullMove (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (base sp array : Word) (count : Nat) (s t : State) : Prop :=
  ∃ mid, ViaNew p live response (base + 0x33d460) (base + 540) sp (word (48 * count)) array s mid ∧
    CheckedTrace p mid t

/-- Only the enlarged header array requires an allocator response. -/
abbrev NullRuntime (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (base sp : Word) (count : Nat) (start : State) : Prop :=
  AllocatorAt p live response base sp (base + 540) (48 * count) start

/-- A full array gains an occupied null slot after all the old entries.
The allocation and relocation preserve the caller's live reads. -/
theorem relocateNull (env : GrowthInputs p live m r bias low fs canary old count)
    (item : readLE m (r 2 + 8) 8 = readLE m (r 2) 8)
    (runtime : NullRuntime p (beforeMove live old count) response
      (bias + coreAMD64StackCopyBase) (low + 16) count
      ⟨bias + coreAMD64StackCopyBase, r, f, m, fs⟩) :
    let base := bias + coreAMD64StackCopyBase
    ∃ array t,
      NullMove p (beforeMove live old count) response base (low + 16) array count
        ⟨base, r, f, m, fs⟩ t ∧
      DataAllocation (beforeMove live old count) p array (48 * count) ∧
      BeforeRelease (beforeMove live old count) base (low + 16) fs canary old array 0
        count r m [] t := by
  intro base
  obtain ⟨more, bound⟩ := env.depth
  obtain ⟨s, path, req⟩ := Eval.Payload.requestGrowth (f := f) env.caller env.top
    more bound env.full.1 env.full.2
  have image := env.caller.code
  have exec := env.caller.exec
  rw [Eval.Copy.copyLocation bias] at path req image exec
  have frame : Span (beforeMove live old count) (low + 16) 120 :=
    beforeMove_prior env.caller.frame
  obtain ⟨regs, flags, heap, first, alloc, pending, top, stored, prev⟩ :=
    allocateArray frame path req runtime
  obtain ⟨dest, apart⟩ := arraySlot alloc more
  obtain ⟨source, access, safe, _⟩ := env.source
  have src := beforeMove_prior (old := old) (count := count) source
  have mapped : Mapped base coreAMD64StackCopy heap :=
    (Heap.Preserved.mapped prev.1 (beforeMove_prior image.span) image.apart image.mapped)
  have same : readLE heap (r 2 + 8) 8 = readLE heap (r 2) 8 := by
    have h0 := prev.1 _ _ (src.field 0 8 (by decide)) (safe.field 0 8 (by decide))
    have h8 := prev.1 _ _ (src.field 8 8 (by decide)) (safe.field 8 8 (by decide))
    simp only [BitVec.add_zero] at h0
    exact h8.trans (item.trans h0.symm)
  obtain ⟨_, ⟨pc, rs, fl, mem, thread⟩, start, site, tls, moving, state⟩ :=
    beginNullMove (f := flags) (fs := fs) mapped top pending stored rfl (BitVec.add_comm _ _)
      (by simpa using env.caller.read.field 0 112 (by decide))
      (by simpa using env.caller.write.field 0 112 (by decide))
      access dest same (apart src) more bound exec
  dsimp only at site tls moving state
  subst pc thread mem
  have now := prev.copyNull frame apart
  have empty := copied_header (sp := low + 16) (apart frame |>.flip |>
    fun h => Output.narrow h (by decide : 112 ≤ 120)) heap
  have olds := bufferLive env.array
  have write : UserSpan p.writable (regs 0) (24 * count) := by
    simpa [UserSpan] using alloc.2.1.field 0 (24 * count) (by omega)
  obtain ⟨_, t, loop, last, fsOK, saved, result⟩ :=
    relocate (f := fl) (fs := fs) (i := 0) (Eval.preserve start mapped exec) exec
      env.array.1.2.1 write (Output.narrow (alloc.apart olds) (by omega))
      (bound.trans (by decide)) more
      ⟨fun _ _ _ => rfl, by simp⟩ (by simpa [word] using moving)
  have gap : DisjointRead (low + 16) 112 old (24 * count) :=
    Output.narrow (env.array.apart env.caller.frame).flip (by decide)
  have separate : DisjointRead (regs 0) (24 * count) (regs 0 + word (24 * count)) 24 := by
    intro k hk
    rw [BitVec.add_assoc, BitVec.add_comm (regs 0), BitVec.add_sub_cancel,
      word, ← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  refine ⟨regs 0, t, ⟨_, first, start.trans loop⟩, alloc, last, fsOK, saved,
    now.after frame ?_, ⟨?_, by simp⟩, ?_⟩
  · exact fun _ _ h _ _ => result.1 _ _ (Output.narrow (alloc.apart h) (by omega))
  · simpa [word] using VectorFrame.header result.1 separate empty
  intro i hi a b c header
  exact result.2 i hi a b c (header.after fun j hj =>
    now.1 _ _ ((olds.field (24 * i) 24 (by omega)).field j 8 hj)
      ((gap.field (24 * i) 24 (by omega)).field j 8 hj))

end BtcLean.Impl.ISA.X86.StackCopy
