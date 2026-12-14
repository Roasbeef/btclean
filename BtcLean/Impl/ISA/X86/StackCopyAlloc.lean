import BtcLean.Impl.ISA.X86.StackCopySpills

/-!
  # Allocating the byte buffer on x86-64

  The header allocation stays live across the second request, which
  uses the size obtained by subtracting the source pointers.

  Checked claims:
  * The reached allocator receives the exact header size and then
    the number of bytes in the source.
  * Each allocation avoids the live regions and the second also
    avoids the first. The source and capacity slots remain usable.
-/

namespace BtcLean.Impl.ISA.X86.StackCopy

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.X86.VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {r regs : Nat → Word} {f : Flags} {m heap out : Memory}
  {base bias sp fs canary fresh ptr buf fn : Word} {n : Nat}
  {live : Word → Prop} {response : State → Option State}


private theorem clearedOutside (m : Memory) (fresh : Word) :
    Framed m (cleared m fresh) fresh 24 := by
  unfold cleared
  iterate 3 apply Framed.write (by decide)
  exact fun _ _ _ => rfl

/-- The length, capacity, source pointer and return slot have their
expected values after the helper clears the allocated header. -/
theorem requested_slotsAt (frame : Span live sp 120)
    (apart : ∀ {a : Word} {k : Nat}, Span live a k → DisjointRead fresh 24 a k)
    (slot : readLE heap (sp + 16#64) 8 = r 2) (n : Nat) :
    let out := requested heap sp fresh base n
    readLE out sp 8 = base + 206 ∧ readLE out (sp + 16#64) 8 = r 2 ∧
    readLE out (sp + 32#64) 8 = word n ∧ Spills live sp heap out := by
  have away := apart frame
  have safe := away.field 16 8 (by decide)
  have link : DisjointRead sp 8 (sp + 16#64) 8 := by
    simpa using (show DisjointRead (sp + 0#64) 8 (sp + 16#64) 8 from
      DisjointRead.atOffsets sp (by decide))
  have len : DisjointRead sp 8 (sp + 32#64) 8 := by
    simpa using (show DisjointRead (sp + 0#64) 8 (sp + 32#64) 8 from
      DisjointRead.atOffsets sp (by decide))
  dsimp only [requested]
  refine ⟨Scan.read_eight .., ?_, ?_, ?_⟩
  · rw [link.read_store, DisjointRead.read_field _ _ _ _ _ _ _ (by decide),
      clearedOutside _ _ _ _ safe, slot]
  · rw [len.read_store, Scan.read_eight]
  intro a k inside gap spill
  rw [(Output.narrow gap (by decide : 8 ≤ 24)).read_store, spill.read_store,
    clearedOutside _ _ _ _ (apart inside)]

/-- For the base slot the allocation itself separates the header from
all live bytes and therefore from each saved word. -/
theorem requested_slots (env : Inputs p live m r base sp fs canary)
    (alloc : StackMove.Allocation live p fresh)
    (slot : readLE heap (sp + 16#64) 8 = r 2) (n : Nat) :
    let out := requested heap sp fresh base n
    readLE out sp 8 = base + 206 ∧ readLE out (sp + 16#64) 8 = r 2 ∧
    readLE out (sp + 32#64) 8 = word n ∧ Spills live sp heap out :=
  requested_slotsAt env.frame (Heap.Fresh.apart alloc) slot n

/-- Both allocator calls reach the pinned entry. With the two responses
the helper reloads the source from its private frame and can initialize
the element from the fresh payload buffer. -/
theorem allocate {bytes : List UInt8} (env : Inputs p live m r base sp fs canary)
    (empty : Output.Header m (r 7) 0 0 0)
    (payload : Output.Holds m (r 2) buf (buf + word bytes.length) bytes)
    (src : Span live buf bytes.length) (gap : DisjointRead sp 112 buf bytes.length)
    (pos : 0 < bytes.length) (bound : bytes.length ≤ 520)
    (header : Runtime p live response base sp ⟨base, r, f, m, fs⟩)
    (data : DataRuntime p live response base sp bytes.length ⟨base, r, f, m, fs⟩) :
    ∃ (fresh : Word) (regs : Nat → Word) (flags : Flags) (out : Memory),
      Both p live response base sp fresh (regs 0) bytes.length
        ⟨base, r, f, m, fs⟩ ⟨base + 206, regs, flags, out, fs⟩ ∧
      StackMove.Allocation live p fresh ∧
      DataAllocation (withHeader live fresh) p (regs 0) bytes.length ∧
      Acquired r regs fresh ∧ regs 4 = sp + 8 ∧
      readLE out (sp + 16#64) 8 = r 2 ∧ readLE out (sp + 32#64) 8 = word bytes.length ∧
      Waiting live sp canary r m out := by
  obtain ⟨fresh, regs, flags, heap, first, alloc, pending, ptr, top, source, prev⟩ :=
    allocateHeader env empty header
  have item := sourceAfter env payload src gap prev.1
  have target : (base + 0x33d460).toNat < 2 ^ 47 := by
    have firstByte := (env.entry.2 0 (by decide +kernel)).1
    rwa [show BitVec.ofNat 64 0 = 0 from rfl, addZero] at firstByte
  obtain ⟨_, ⟨pc, rs, fl, mem, thread⟩, path, site, segment, stack, size, held, value⟩ :=
    requestData (f := flags) (fs := fs) (env.code.after prev.1).mapped top pending source ptr
      (by simpa using env.read.field 0 112 (by decide)) env.write env.source.2.1 alloc.2.1
      item.1 pos bound (Heap.Fresh.apart alloc env.source.1) target env.exec
  dsimp only at site segment stack size held value
  subst pc thread mem
  obtain ⟨link, slot, length, keep⟩ := requested_slots env alloc source bytes.length
  have image := Eval.preserve path (env.alloc.after prev.1).mapped env.entry
  obtain ⟨⟨addr, result, ff, out, seg⟩, reply, resume, storage⟩ :=
    data fresh _ _ first alloc path rfl image env.entry stack env.aligned link size pos bound
  obtain ⟨back, rsp, tls, kept, unchanged⟩ := id resume
  dsimp only at back rsp tls kept unchanged storage
  rw [stack] at back
  rw [link] at back
  rw [stack] at rsp
  subst addr seg
  refine ⟨fresh, result, ff, out, ⟨_, first, _, _, path, rfl, image, env.entry, stack, link,
    size, reply, resume, rfl, .refl⟩, alloc, storage, ?_, rsp, ?_, ?_, ?_⟩
  · simp (disch := decide) only [Acquired, kept]
    exact held
  · exact (unchanged.read (priorLive fresh (env.frame.field 16 8 (by decide)))).trans slot
  · exact (unchanged.read (priorLive fresh (env.frame.field 32 8 (by decide)))).trans length
  apply prev.after env.frame
  intro a j span sep spill
  exact (unchanged.read (priorLive fresh span)).trans (keep a j span sep spill)

end BtcLean.Impl.ISA.X86.StackCopy
