import BtcLean.Impl.ISA.X86.StackCopyEmptyMove

/-!
  # Returning from the x86-64 growth helper after an empty push

  The old array is discarded after relocation. The release must
  preserve the caller and the doubled array. The appended element
  has no payload to protect.

  Checked claims:
  * The helper releases exactly the old allocation and returns.
  * The published stack retains every old element and one null slot.
-/

namespace BtcLean.Impl.ISA.X86.StackCopy

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open Eval.Payload (withBuffer bufferLive freshPrior)

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop} {response : State → Option State}
  {r : Nat → Word} {f : Flags} {m : Memory}
  {bias low fs canary old array : Word} {count : Nat} {s : State}

/-- The delete response, final stores, guard check and RET preserve
the relocated headers and the null slot. No payload is involved. -/
theorem returns_nullRelocated
    (env : GrowthInputs p live m r bias low fs canary old count)
    (alloc : DataAllocation (beforeMove live old count) p array (48 * count))
    (moved : BeforeRelease (beforeMove live old count) (bias + coreAMD64StackCopyBase)
      (low + 16) fs canary old array 0 count r m [] s)
    (runtime : ReleaseRuntime p (withBuffer live array (48 * count)) response
      (bias + coreAMD64StackCopyBase) (low + 16) old count s) :
    ∃ back, ViaRelease p (withBuffer live array (48 * count)) response
        (bias + coreAMD64StackCopyBase) (low + 16) old count s back ∧
      Returns p back (Appended live r (low + 16) fs old array 0 count m []) := by
  obtain ⟨pc, regs, f, mem, thread⟩ := s
  obtain ⟨site, tls, held, ⟨kept, localSaves, cap⟩, inserted, earlier⟩ := moved
  dsimp only at site tls held kept localSaves cap inserted earlier
  subst pc thread
  have h := env.caller
  have retain {a : Word} {k : Nat} (span : Span live a k) :
      Span (withBuffer live array (48 * count)) a k := span.mono fun _ h => .inl h
  have prior : Heap.Preserved live (low + 16) 112 m mem :=
    fun a j span gap => kept a j (beforeMove_prior span) gap
  have code := h.code.after prior
  have exec := h.exec
  rw [Eval.Copy.copyLocation bias] at code exec
  have delAddr : bias + coreAMD64SizedDeleteBase =
      bias + coreAMD64StackCopyBase + 0x33b8e0 := by rw [BitVec.add_assoc]; rfl
  obtain ⟨delLive, loaded, fetch⟩ := env.release
  rw [delAddr] at delLive loaded fetch
  have del := prior.mapped delLive
    (Output.narrow (Eval.Payload.textAway h.write fetch) (by decide)) loaded
  obtain ⟨head, read, write, outside⟩ := h.output
  have apart := outside.storeField 16 120 (by decide)
  have gap := Output.narrow apart (by decide : 112 ≤ 120)
  have limit := (prior _ _ (head.field 16 8 (by decide)) (gap.field 16 8 (by decide))).trans
    env.full.1.2.2
  have top : r 4 = low + 16 + 112 := by rw [env.top, BitVec.add_assoc]; rfl
  have link : readLE mem (r 4) 8 = readLE m (r 4) 8 := by
    rw [top]
    exact prior _ _ (h.frame.field 112 8 (by decide)) (link_apart _)
  obtain ⟨key, access, value, away, safe⟩ := h.key
  have clear := away.storeField 16 112 (by decide)
  obtain ⟨back, via, last, t, trace, ret, step, target, seg, restored, header, same⟩ :=
    returns_moved code.mapped exec (retain code.span) del fetch
      env.array.1.1 env.depth.1 env.depth.2 read write limit held h.read
      (by simpa using h.write.field 0 8 (by decide)) (retain h.frame) apart.flip
      h.aligned top (by rw [link]; exact env.link) access (retain key) clear safe
      ((prior _ _ key clear).trans value) localSaves cap runtime
  have arrayLive : Span (withBuffer live array (48 * count)) array (48 * count) :=
    bufferLive (freshPrior alloc fun _ h => .inl h)
  have separate := (alloc.apart (beforeMove_prior head)).flip
  have area := Output.narrow (alloc.apart (beforeMove_prior h.frame)).flip (by decide : 8 ≤ 120)
  have slots (j : Nat) (hj : j ≤ count) (i : Nat) (hi : i + 8 ≤ 24) :
      readLE t.mem (array + word (24 * j) + word i) 8 =
      readLE mem (array + word (24 * j) + word i) 8 := by
    have fits : 24 * j + 24 ≤ 48 * count := by have := env.depth.1; omega
    exact same _ _ ((arrayLive.field _ _ fits).field i 8 hi)
      ((area.field _ _ fits).field i 8 hi) ((separate.field _ _ fits).field i 8 hi)
  refine ⟨back, via, last, t, trace, ret, step, target.trans link, seg, restored, header,
    ⟨inserted.1.after (slots count le_rfl), by simp⟩,
    fun j hj a b c h => (earlier j hj a b c h).after (slots j hj.le), ?_⟩
  exact fun a k span free sep =>
    (same a k (retain span) (Output.narrow free (by decide)) sep).trans (prior a k span free)

/-- With equal source cursors the growth helper requests one array and
one release, then returns the enlarged stack with the existing headers
in order and the null slot at the end. -/
theorem returns_nullGrowth (env : GrowthInputs p live m r bias low fs canary old count)
    (item : readLE m (r 2 + 8) 8 = readLE m (r 2) 8)
    (header : NullRuntime p (beforeMove live old count) response
      (bias + coreAMD64StackCopyBase) (low + 16) count
      ⟨bias + coreAMD64StackCopyBase, r, f, m, fs⟩)
    (release : ∀ array t, ReleaseRuntime p (withBuffer live array (48 * count)) response
      (bias + coreAMD64StackCopyBase) (low + 16) old count t) :
    let base := bias + coreAMD64StackCopyBase
    ∃ array t back,
      NullMove p (beforeMove live old count) response base (low + 16) array count
        ⟨base, r, f, m, fs⟩ t ∧
      DataAllocation (beforeMove live old count) p array (48 * count) ∧
      ViaRelease p (withBuffer live array (48 * count)) response base (low + 16) old count t back ∧
      Returns p back (Appended live r (low + 16) fs old array 0 count m []) := by
  obtain ⟨array, t, path, alloc, moved⟩ := relocateNull (f := f) env item header
  obtain ⟨back, deleted, result⟩ := returns_nullRelocated env alloc moved (release _ _)
  exact ⟨array, t, back, path, alloc, deleted, result⟩

end BtcLean.Impl.ISA.X86.StackCopy
