import BtcLean.Impl.ISA.X86.StackCopyMoveLoop

/-!
  # The growing x86-64 stack before releasing the old storage

  The last new header and its byte buffer are disjoint from the
  old headers' destination. Thus the copy loop preserves the new
  item constructed just before it starts.

  Checked claims:
  * Relocation preserves the exact new payload and the caller frame.
  * The new array contains every old header at its original index.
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

/-- The new allocation holds the earlier elements followed by the
new vector. The old allocation remains live until the sized release. -/
def BeforeRelease (live : Word → Prop) (base sp fs canary beginPtr array ptr : Word)
    (count : Nat) (r : Nat → Word) (m : Memory) (bytes : List UInt8) (t : State) : Prop :=
  t.pc = base + 333 ∧ t.fsBase = fs ∧
    Moving sp beginPtr (beginPtr + word (24 * count)) array (beginPtr + word (24 * count))
      (array + word (24 * count)) r t.regs ∧
    WaitingAt live sp canary (word (2 * count)) r m t.mem ∧
    Output.Holds t.mem (array + word (24 * count)) ptr (ptr + word bytes.length) bytes ∧
    ∀ i, i < count → ∀ a b c, Output.Header m (beginPtr + word (24 * i)) a b c →
      Output.Header t.mem (array + word (24 * i)) a b c

private theorem slotAfter (array : Word) (bound : count ≤ 1000) :
    DisjointRead array (24 * count) (array + word (24 * count)) 24 := by
  intro k hk
  rw [BitVec.add_assoc, BitVec.add_comm array, BitVec.add_sub_cancel,
    word, ← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

/-- Copying and advancing the new element's end preserves the old
live set and leaves the source bytes at the insertion position. -/
theorem filledGrowth (frame : Span live sp 120)
    (src : Span live buf bytes.length) (gap : DisjointRead sp 112 buf bytes.length)
    (content : ∀ i, ∀ hi : i < bytes.length, m (buf + word i) = bytes[i].toBitVec)
    (more : 0 < count)
    (prev : WaitingAt live sp canary (word (2 * count)) r m heap)
    (alloc : DataAllocation live p array (48 * count))
    (storage : DataAllocation (withBuffer live array (48 * count)) p ptr bytes.length)
    (copy : CopiedAt (withBuffer live array (48 * count)) base beginPtr count array sp fs
      (array + word (24 * count)) buf ptr bytes.length r
      (prepared heap (array + word (24 * count)) ptr bytes.length) t) :
    let slot := array + word (24 * count)
    let done := filledHeader t.mem slot ptr bytes.length
    WaitingAt live sp canary (word (2 * count)) r m done ∧
      Output.Holds done slot ptr (ptr + word bytes.length) bytes := by
  let slot := array + word (24 * count)
  have space := (bufferLive alloc).field (24 * count) 24 (by omega)
  obtain ⟨_, away⟩ := arraySlot alloc more
  have intact := (initialHeader heap slot ptr bytes.length).after
    (fun i hi => copy.2.2.2.1 _ _ (space.field i 8 hi)
      ((Output.narrow (away frame).flip (by decide : 24 ≤ 120)).field i 8 hi))
  have write : Framed t.mem (filledHeader t.mem slot ptr bytes.length) slot 24 := by
    unfold filledHeader
    exact Framed.write (by decide) (fun _ _ _ => rfl)
  have init := prepared_frame heap slot ptr bytes.length
  refine ⟨prev.after frame ?_, intact.setFinish _, ?_⟩
  · intro a k span safe _
    exact (write _ _ (away span)).trans
      ((copy.2.2.2.1 a k (span.mono fun _ h => .inl h) safe).trans (init _ _ (away span)))
  intro i hi
  exact (write.byte (Heap.Fresh.apart storage space).flip hi).trans
    ((copy.2.2.2.2 i hi).trans ((init.byte (away src) hi).trans
      ((prev.1.byte src gap hi).trans (content i hi))))

/-- Starting at the end update after either transfer path, the checked
loop moves the old range and retains the insertion and saved words. -/
theorem relocateGrowth
    (code : Heap.Image live sp 112 m base coreAMD64StackCopy)
    (exec : UserSpan p.executable base coreAMD64StackCopy.size)
    (frame : Span live sp 120) (old : Span live beginPtr (24 * count))
    (safe : DisjointRead sp 112 beginPtr (24 * count))
    (read : UserSpan p.readable beginPtr (24 * count))
    (src : Span live buf bytes.length) (gap : DisjointRead sp 112 buf bytes.length)
    (content : ∀ i, ∀ hi : i < bytes.length, m (buf + word i) = bytes[i].toBitVec)
    (more : 0 < count) (bound : count ≤ 1000)
    (prev : WaitingAt live sp canary (word (2 * count)) r m heap)
    (alloc : DataAllocation live p array (48 * count))
    (storage : DataAllocation (withBuffer live array (48 * count)) p ptr bytes.length)
    (copy : CopiedAt (withBuffer live array (48 * count)) base beginPtr count array sp fs
      (array + word (24 * count)) buf ptr bytes.length r
      (prepared heap (array + word (24 * count)) ptr bytes.length) t) :
    CheckedArrives p t
      (BeforeRelease live base sp fs canary beginPtr array ptr count r m bytes) := by
  obtain ⟨now, item⟩ := filledGrowth frame src gap content more prev alloc storage copy
  obtain ⟨pc, regs, f, before, thread⟩ := t
  obtain ⟨site, tls, held, keep, _⟩ := copy
  dsimp only at site tls held keep now item
  subst pc thread
  have mapped : Mapped base coreAMD64StackCopy before :=
    keep.mapped (code.span.mono (fun _ h => .inl h)) (Output.narrow code.apart (by decide))
      ((prepared_frame _ _ _ _).mapped ((arraySlot alloc more).2 code.span)
        (code.after prev.1).mapped)
  obtain ⟨valid, ⟨addr, rs, flags, mem, seg⟩, path, atLoop, same, moving, done⟩ :=
    beginMove (f := f) (fs := fs) mapped held (arraySlot alloc more).1 more bound exec
  dsimp only at atLoop same moving done
  subst addr seg mem
  have write : UserSpan p.writable array (24 * count) := by
    simpa [UserSpan] using alloc.2.1.field 0 (24 * count) (by omega)
  obtain ⟨_, t, loop, last, fsOK, saved, result⟩ :=
    relocate (f := flags) (fs := fs) (i := 0) (Eval.preserve path mapped exec) exec read write
      (Output.narrow (alloc.apart old) (by omega)) (bound.trans (by decide)) more
      ⟨fun _ _ _ => rfl, by simp⟩ (by simpa [word] using moving)
  refine ⟨valid, t, path.trans loop, last, fsOK, saved, now.after frame ?_,
    ⟨VectorFrame.header result.1 (slotAfter _ bound) item.1, ?_⟩, ?_⟩
  · exact fun _ _ h _ _ => result.1 _ _ (Output.narrow (alloc.apart h) (by omega))
  · intro i hi
    have gap := (Heap.Fresh.apart storage (bufferLive alloc)).flip
    exact (result.1.byte (Output.narrow gap (by omega)) hi).trans (item.2 i hi)
  intro i hi a b c header
  exact result.2 i hi a b c (header.after fun j hj =>
    now.1 _ _ ((old.field (24 * i) 24 (by omega)).field j 8 hj)
      ((safe.field (24 * i) 24 (by omega)).field j 8 hj))

end BtcLean.Impl.ISA.X86.StackCopy
