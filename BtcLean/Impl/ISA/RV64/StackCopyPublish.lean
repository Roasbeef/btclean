import BtcLean.Impl.ISA.RV64.StackCopyPayload

/-!
  # Returning a filled RV64 stack element

  The element header allocated by the first call stays live during
  the second allocation and any subsequent library call. Publication
  advances the end pointer without disturbing the copied bytes.

  Checked claims:
  * After the two allocations the helper copies the exact payload,
    publishes one element and returns to its caller.
  * The guards and saved registers are recovered.
  * Live reads outside the stack header and helper frame survive.
-/

namespace BtcLean.Impl.ISA.RV64.StackCopy

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop} {response : State → Option State}
  {fn bias base sp guard canary fresh buf ptr a : Word} {n k : Nat}
  {s t : State} {m heap out : Memory} {r regs : Nat → Word}

/-- The first allocation remains live while the byte buffer is allocated and filled. -/
def withHeader (live : Word → Prop) (fresh x : Word) : Prop :=
  live x ∨ (x - fresh).toNat < 24

/-- The extended live set contains every original range. -/
theorem priorLive (fresh : Word) (span : Span live a k) : Span (withHeader live fresh) a k :=
  span.mono (fun _ h => .inl h)

/-- The allocated element occupies 24 live bytes. -/
theorem elementLive (space : StackMove.Allocation live p fresh) :
    Span (withHeader live fresh) fresh 24 := by
  refine ⟨space.2.1.1, ?_⟩
  intro i hi
  right
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega)]
  exact hi

/-- The caller observes one new nonempty vector with precisely the
original source bytes and its unchanged protected memory. -/
def Filled (live : Word → Prop) (r : Nat → Word) (sp fresh ptr : Word)
    (m : Memory) (bytes : List UInt8) (t : State) : Prop :=
  t.pc = r 1 ∧ GetOp.Restored r t.regs ∧
  Output.Header t.mem (r 10) fresh (fresh + 24) (fresh + 24) ∧
  Output.Holds t.mem fresh ptr (ptr + word bytes.length) bytes ∧
  ∀ a j, Span live a j → DisjointRead sp 112 a j → DisjointRead (r 10) 24 a j →
    readLE t.mem a j = readLE m a j

private theorem publishHeader {stack : Word}
    (alloc : StackMove.Allocation live p fresh)
    (copy : Copied (withHeader live fresh) base sp guard fresh buf ptr n r m t)
    (st : Span live stack 24) :
    Output.Header (published t.mem stack fresh ptr n) fresh ptr (ptr + word n) (ptr + word n) ∧
    Output.Header (published t.mem stack fresh ptr n) stack fresh (fresh + 24) (fresh + 24) := by
  apply published_headers (alloc.1.apart st)
  exact (prepared_header m fresh ptr n).after fun i hi =>
    copy.2.2.1.read ((elementLive alloc).field i 8 hi)

private theorem payloadByte {stack : Word}
    (alloc : StackMove.Allocation live p fresh)
    (bytes : Heap.Fresh (withHeader live fresh) p.readable p.writable 0 0 ptr n)
    (copy : Copied (withHeader live fresh) base sp guard fresh buf ptr n r m t)
    (st : Span live stack 24) (source : Span live buf n) (i : Nat) (hi : i < n) :
    published t.mem stack fresh ptr n (ptr + word i) = m (buf + word i) := by
  have same := published_read (ptr := ptr) (n := n)
    ((bytes.1.apart (priorLive fresh st)).field i 1 (by omega))
    ((bytes.1.apart (elementLive alloc)).field i 1 (by omega)) t.mem
  rw [readByte, readByte] at same
  apply Eq.trans _ (copy.bytes (Heap.Fresh.apart alloc source) i hi)
  simpa [word, BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) same

/-- Once the payload has been copied the constructor installs the
element, checks its saved guard and returns through the original link. -/
theorem returns_copied {bytes : List UInt8}
    (env : Inputs p live m r base sp guard canary)
    (alloc : StackMove.Allocation live p fresh)
    (data : Heap.Fresh (withHeader live fresh) p.readable p.writable 0 0 ptr bytes.length)
    (source : Span live buf bytes.length)
    (payload : Output.Holds heap (r 12) buf (buf + word bytes.length) bytes)
    (saved : Saved heap sp canary r) (kept : Heap.Preserved live sp 112 m heap)
    (copy : Copied (withHeader live fresh) base sp guard fresh buf ptr bytes.length r heap t) :
    Returns p t (Filled live r sp fresh ptr m bytes) := by
  have sv := env.stackVec.1
  have gap := env.stackVec.2.2.2.2
  have image := (env.code.after kept).mapped
  have ready := (prepared_frame heap fresh ptr bytes.length).mapped
    (Heap.Fresh.apart alloc env.code.span) image
  have mapped := copy.2.2.1.mapped (priorLive fresh env.code.span) ready
  have aligned : sp.toNat % 8 = 0 := by have := env.aligned; omega
  have fa : fresh.toNat % 8 = 0 := by have := alloc.2.2.1; omega
  have site := copy.1
  have held := copy.2.1
  obtain ⟨pc, rs, mem⟩ := t
  dsimp only at site held mapped
  subst pc
  obtain ⟨⟨pc, next, out⟩, run, addr, last, writes⟩ :=
    publish mapped env.stackVec.2.2.1 env.stackVec.2.2.2.1 alloc.2.1 fa held env.exec
  dsimp only at addr last writes
  subst pc out
  have preserve (a : Word) (k : Nat) (span : Span live a k)
      (apart : DisjointRead (r 10) 24 a k) :
      readLE (published mem (r 10) fresh ptr bytes.length) a k = readLE heap a k :=
    (published_read apart (Heap.Fresh.apart alloc span) mem).trans
      (copy.read (priorLive fresh span) (Heap.Fresh.apart alloc span))
  obtain ⟨key, valid, val, guardGap, guardSt⟩ := env.key
  have good := (preserve _ _ key guardSt).trans ((kept _ _ key guardGap).trans val)
  have same (off : Word) (hi : off.toNat + 8 ≤ 112) :
      readLE (published mem (r 10) fresh ptr bytes.length) (sp + off) 8 =
      readLE heap (sp + off) 8 :=
    preserve _ _ (by simpa using env.frame.field off.toNat 8 hi)
      (by simpa using gap.flip.field off.toNat 8 hi)
  have intact : Saved (published mem (r 10) fresh ptr bytes.length) sp canary r := by
    simp (disch := decide) only [Saved, same]
    exact saved
  apply Returns.prepend run
  obtain ⟨before, after, path, ret, step, link, restored, eq⟩ :=
    cleanup (run.mapped mapped env.exec.2) env.read aligned env.stack env.link
      valid good intact last env.exec
  refine ⟨before, after, path, ret, step, link, restored, ?_⟩
  rw [eq]
  obtain ⟨elem, stack⟩ := publishHeader alloc copy sv
  exact ⟨stack, ⟨elem, fun i hi =>
    (payloadByte alloc data copy sv source i hi).trans (payload.2 i hi)⟩,
    fun a j span sep apart => (preserve a j span apart).trans (kept a j span sep)⟩

end BtcLean.Impl.ISA.RV64.StackCopy
