import BtcLean.Impl.ISA.X86.StackCopyFull

/-!
  # Publishing a relocated x86-64 stack

  Only the abandoned array may cease to be live on release. The
  new array and payload, old payloads protected by the caller,
  and the caller frame remain live.

  Checked claims:
  * The old storage lies outside the release protection.
  * The checked return installs the new array and preserves every earlier header.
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

open Eval.Payload (freshPrior)

variable {low old : Word}

/-- Both new allocations and the caller's live bytes survive sized delete. -/
def afterMove (live : Word → Prop) (array ptr : Word) (count n : Nat) :=
  withBuffer (withBuffer live array (48 * count)) ptr n

/-- Earlier live ranges are still protected during delete. -/
theorem afterMove_prior {a : Word} {k : Nat} (span : Span live a k) :
    Span (afterMove live array ptr count n) a k :=
  span.mono (fun _ h => .inl (.inl h))

/-- The release protects both new allocations and may overwrite
every byte of the old allocation. -/
theorem releaseSpans (oldAlloc : DataAllocation live p old (24 * count))
    (alloc : DataAllocation (beforeMove live old count) p array (48 * count))
    (storage : DataAllocation (bothArrays live old array count) p ptr n) :
    Span (afterMove live array ptr count n) array (48 * count) ∧
    Span (afterMove live array ptr count n) ptr n ∧
    Span (fun a => ¬afterMove live array ptr count n a) old (24 * count) := by
  have dst : DataAllocation live p array (48 * count) := freshPrior alloc fun _ h => .inl h
  have data : DataAllocation (withBuffer live array (48 * count)) p ptr n :=
    freshPrior storage fun _ h => h.imp_left .inl
  have span := bufferLive oldAlloc
  have apart := alloc.apart span
  have separate := storage.apart (span.mono (fun _ h => .inl h))
  refine ⟨(bufferLive dst).mono (fun _ h => .inl h), bufferLive data, oldAlloc.2.1.1, ?_⟩
  intro i hi member
  rcases member with (prev | slot) | byte
  · exact oldAlloc.1.2.2.2 i hi prev
  · exact (Nat.not_lt_of_ge (apart i hi)) slot
  · exact (Nat.not_lt_of_ge (separate i hi)) byte

/-- The returned stack has one more element, twice the capacity,
the previous headers in order and the exact appended payload. -/
def Appended (live : Word → Prop) (r : Nat → Word) (sp fs old array ptr : Word) (count : Nat)
    (m : Memory) (bytes : List UInt8) (t : State) : Prop :=
  t.pc = readLE m (r 4) 8 ∧ t.fsBase = fs ∧ GetOp.Restored r t.regs ∧
    Output.Header t.mem (r 7) array (array + word (24 * (count + 1)))
      (array + word (48 * count)) ∧
    Output.Holds t.mem (array + word (24 * count)) ptr (ptr + word bytes.length) bytes ∧
    (∀ i, i < count → ∀ a b c,
      Output.Header m (old + word (24 * i)) a b c →
      Output.Header t.mem (array + word (24 * i)) a b c) ∧
    ∀ a k, Span live a k → DisjointRead sp 112 a k → DisjointRead (r 7) 24 a k →
      readLE t.mem a k = readLE m a k

/-- The delete response, final stores, guard check and RET preserve
the relocated headers and the newly inserted bytes, independently
of subsequent changes to the old array. -/
theorem returns_relocated
    (env : GrowthInputs p live m r bias low fs canary old count)
    (alloc : DataAllocation (beforeMove live old count) p array (48 * count))
    (storage : DataAllocation (bothArrays live old array count) p ptr bytes.length)
    (moved : BeforeRelease (beforeMove live old count) (bias + coreAMD64StackCopyBase)
      (low + 16) fs canary old array ptr count r m bytes s)
    (runtime : ReleaseRuntime p (afterMove live array ptr count bytes.length) response
      (bias + coreAMD64StackCopyBase) (low + 16) old count s) :
    ∃ back, ViaRelease p (afterMove live array ptr count bytes.length) response
        (bias + coreAMD64StackCopyBase) (low + 16) old count s back ∧
      Returns p back (Appended live r (low + 16) fs old array ptr count m bytes) := by
  obtain ⟨pc, regs, f, mem, thread⟩ := s
  obtain ⟨site, tls, held, ⟨kept, localSaves, cap⟩, inserted, earlier⟩ := moved
  dsimp only at site tls held kept localSaves cap inserted earlier
  subst pc thread
  have h := env.caller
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
    returns_moved code.mapped exec (afterMove_prior code.span) del fetch
      env.array.1.1 env.depth.1 env.depth.2 read write limit held h.read
      (by simpa using h.write.field 0 8 (by decide)) (afterMove_prior h.frame) apart.flip
      h.aligned top (by rw [link]; exact env.link) access (afterMove_prior key) clear safe
      ((prior _ _ key clear).trans value) localSaves cap runtime
  obtain ⟨arrayLive, byteLive, _⟩ := releaseSpans env.array alloc storage
  have separate := (alloc.apart (beforeMove_prior head)).flip
  have area := Output.narrow (alloc.apart (beforeMove_prior h.frame)).flip (by decide : 8 ≤ 120)
  have slots (j : Nat) (hj : j ≤ count) (i : Nat) (hi : i + 8 ≤ 24) :
      readLE t.mem (array + word (24 * j) + word i) 8 =
      readLE mem (array + word (24 * j) + word i) 8 := by
    have fits : 24 * j + 24 ≤ 48 * count := by have := env.depth.1; omega
    exact same _ _ ((arrayLive.field _ _ fits).field i 8 hi)
      ((area.field _ _ fits).field i 8 hi) ((separate.field _ _ fits).field i 8 hi)
  refine ⟨back, via, last, t, trace, ret, step, target.trans link, seg, restored, header,
    ⟨inserted.1.after (slots count le_rfl), ?_⟩, ?_, ?_⟩
  · intro i hi
    have data := (storage.apart ((beforeMove_prior head).mono (fun _ h => .inl h))).flip
    have clearData := Output.narrow (storage.apart
      ((beforeMove_prior h.frame).mono (fun _ h => .inl h))).flip (by decide : 8 ≤ 120)
    have eq := same _ _ (byteLive.field i 1 (by omega)) (clearData.field i 1 (by omega))
      (data.field i 1 (by omega))
    rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte] at eq
    apply Eq.trans _ (inserted.2 i hi)
    simpa [word, BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq
  · exact fun j hj a b c h => (earlier j hj a b c h).after (slots j hj.le)
  exact fun a k span free sep =>
    (same a k (afterMove_prior span) (Output.narrow free (by decide)) sep).trans
      (prior a k span free)

end BtcLean.Impl.ISA.X86.StackCopy
