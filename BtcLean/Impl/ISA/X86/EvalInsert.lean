import BtcLean.Impl.ISA.X86.EvalSerialize

/-!
  # The second helper call from the x86-64 number handler

  The move helper uses the return slot just popped by the serializer.
  The byte allocated by the first call must remain live during the second
  allocation, even though the lower 32 bytes of the first frame are dead.

  Checked claims:
  * The second CALL preserves the temporary header and the payload.
  * The first stack element contains the exact ScriptNum encoding.
  * Both allocation requests target the same linked function.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Numeric

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.RV64 (Span Permissions)

set_option maxRecDepth 65536

variable {live : Word → Prop} {p : Permissions} {r rs : Nat → Word}
  {m out : Memory} {base low slot stack sp fs canary buf fresh a : Word} {n : Nat}
  {f : Flags} {response : State → Option State} {s t : State}

/-- These reads must survive the number call and both pushed links. -/
structure Stable (live : Word → Prop) (base low slot stack fs arg : Word) : Prop where
  /-- The call instruction remains mapped. -/
  handler : Outside live low slot base dispatch.size
  /-- The insertion helper remains mapped. -/
  code : Outside live low slot (base + -0x1f76) coreAMD64StackMove.size
  /-- The allocator remains mapped at the second request. -/
  alloc : Outside live low slot (base + -0x1f76 + 0x2d7bf0) coreAMD64OperatorNew.size
  /-- The thread keeps its TLS canary. -/
  key : Outside live low slot (fs + 40) 8
  /-- The old stack is still empty. -/
  empty : Outside live low slot stack 24
  /-- The script stack pointer is still available in the interpreter frame. -/
  argSlot : Outside live low slot arg 8

/-- Pushing a new return word leaves reads outside the reserved space unchanged. -/
theorem Keeps.push {link : Word} (keep : Keeps live low slot m out) :
    Keeps live low slot (pushLink m low link) (pushLink out low link) := by
  intro a j safe
  rw [pushLink_read safe.2.1, pushLink_read safe.2.1, keep _ _ safe]

private theorem Keeps.image {image : Array (BitVec 8)} (keep : Keeps live low slot m out)
    (safe : Outside live low slot a image.size) (old : Heap.Image live sp 96 m a image) :
    Heap.Image (owned live buf) sp 96 out a image :=
  ⟨old.span.mono (fun _ h => .inl h), old.apart, keep.mapped safe old.mapped⟩

/-- The saved header and fresh byte establish the actual move helper layout
after pushing the new link and extending the live set. -/
theorem moveInputs {arg : Word}
    (h : StackMove.Inputs p live (pushLink m low (base + 1174))
      (arguments r low stack slot) (base + -0x1f76) (low + 32) fs canary)
    (safe : Stable live base low slot stack fs arg)
    (keep : Keeps live low slot m out)
    (top : rs 4 = low + 128#64) (dst : rs 7 = stack) (src : rs 6 = slot) :
    StackMove.Inputs p (owned live buf) (pushLink out low (base + 1174))
      rs (base + -0x1f76) (low + 32) fs canary := by
  obtain ⟨v, sr, sw, gap, sep⟩ := h.output
  obtain ⟨ptr, access, write, apart⟩ := h.source
  obtain ⟨key, check, value, outside, o, i⟩ := h.key
  have same := keep.push (link := base + 1174)
  refine ⟨same.image safe.code h.code, same.image safe.alloc h.alloc,
    h.exec, h.entry, ?_, h.aligned, h.frame.mono (fun _ v => .inl v),
    h.read, h.write, ?_, ?_, ?_, ?_⟩
  · rw [top, BitVec.add_assoc]
    rfl
  · have link := h.link
    change (readLE _ (low + 128#64) 8).toNat < 2 ^ 47 at link
    rw [top]
    simp only [pushLink, Scan.read_eight] at link ⊢
    exact link
  · rw [dst, src]
    exact ⟨key.mono (fun _ x => .inl x), check, (same _ _ safe.key).trans value,
      outside, o, i⟩
  · rw [dst, src]
    exact ⟨v.mono (fun _ x => .inl x), sr, sw, gap, sep⟩
  · rw [src]
    exact ⟨ptr.mono (fun _ x => .inl x), access, write, apart⟩

private theorem push_after {link : Word} (safe : DisjointRead (low + 32) 104 a n)
    (m : Memory) : readLE (pushLink m low link) a n = readLE m a n := by
  have h := safe.storeField 96 8 (by decide)
  rw [BitVec.add_assoc] at h
  exact h.read_store _ _

private theorem one (pos : 0 < n) (bound : n ≤ 16) :
    (Script.ScriptNum.encode n).length = 1 := by
  interval_cases n <;> decide +kernel

/-- At the second link, the stack holds a single encoded element,
the old temporary is empty and the caller's live data are intact. -/
def Placed (p : Permissions) (live : Word → Prop) (pc low stack fs : Word)
    (r : Nat → Word) (m : Memory) (n : Nat) (buf fresh : Word) (t : State) : Prop :=
  t.pc = pc ∧ t.fsBase = fs ∧ Registers r t.regs ∧
  Number.Allocation live p buf ∧ StackMove.Allocation (owned live buf) p fresh ∧
  Output.Header t.mem (r 5 + -1488) 0 0 0 ∧
  Output.Header t.mem stack fresh (fresh + 24) (fresh + 24) ∧
  Output.Holds t.mem fresh buf (buf + 1) (Script.ScriptNum.encode n) ∧
  ∀ a j, Outside live low (r 5 + -1488) a j → DisjointRead stack 24 a j →
    readLE t.mem a j = readLE m a j

private theorem pushed {link : Word} {data : List UInt8}
    (arg : Output.Holds m slot buf (buf + 1) data)
    (sep : DisjointRead (low + 32) 104 slot 24)
    (payload : DisjointRead (low + 32) 104 buf data.length) :
    Output.Holds (pushLink m low link) slot buf (buf + 1) data := by
  have frame : Scan.Framed m (pushLink m low link) (low + 32) 104 :=
    fun _ _ h => push_after h _
  exact ⟨VectorFrame.header frame sep arg.1, fun i hi =>
    (frame.byte payload hi).trans (arg.2 i hi)⟩

private theorem moved (pos : 0 < n) (bound : n ≤ 16)
    (env : StackMove.Inputs p live (pushLink m low (base + 1174))
      (arguments r low stack (r 5 + -1488)) (base + -0x1f76) (low + 32) fs canary)
    (atLink : Serialized p live base low fs r m n buf s)
    (top : rs 4 = low + 128#64) (spEq : r 4 = low + 136)
    (dst : rs 7 = stack) (src : rs 6 = r 5 + -1488)
    (regs : ∀ j, j ≠ 4 → j ≠ 6 → j ≠ 7 → rs j = s.regs j)
    (done : StackMove.Returned (owned live buf) p rs (low + 32) fs
      (pushLink s.mem low (base + 1174)) buf (buf + 1) (buf + 1) fresh t) :
    Placed p live (base + 1174) low stack fs r m n buf fresh t := by
  obtain ⟨_, _, original, byte, payload, unchanged⟩ := atLink
  have len := one pos bound
  have transferred : Output.Holds t.mem fresh buf (buf + 1) (Script.ScriptNum.encode n) := by
    have actual : StackMove.Returned (owned live buf) p rs (low + 32) fs
        (pushLink s.mem low (base + 1174)) buf
        (buf + Tokenizer.word (Script.ScriptNum.encode n).length) (buf + 1) fresh t := by
      rw [len]
      exact done
    apply actual.holds
    · rw [src]
      apply pushed payload
      · exact env.source.2.2.2.flip
      · rw [len]
        exact byte.1.apart env.frame
    · rw [len]
      exact own live buf
    · rw [len]
      exact Output.narrow (byte.1.apart env.frame) (by decide)
    · rw [len, dst]
      exact byte.1.apart env.output.1
    · rw [len, src]
      exact byte.1.apart env.source.1
  obtain ⟨pc, thread, restored, alloc, cleared, _, placed, keep⟩ := done
  rw [src] at cleared
  rw [dst] at placed
  rw [dst, src] at keep
  refine ⟨?_, thread, ?_, byte, alloc, cleared, placed, transferred, ?_⟩
  · rw [pc, top]
    exact Scan.read_eight ..
  · obtain ⟨a, b, c, d, e, g, h⟩ := restored
    obtain ⟨s3, _, s5, s12, s13, s14, s15⟩ := original
    simp (disch := decide) only [Registers, a, b, c, d, e, g, h, regs, top, spEq,
      s3, s5, s12, s13, s14, s15, BitVec.add_assoc, and_true, true_and]
    rfl
  · intro a j range away
    rw [keep a j (range.1.mono (fun _ h => .inl h))
      (range.2.1.storeField 32 96 (by decide)) away range.2.2,
      pushLink_read range.2.1, unchanged a j range]

/-- The second runtime contract applies after the first allocation,
with the serialized byte added to the live set. -/
def SecondRuntime (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (base low : Word) (entry : State) : Prop :=
  ∀ buf s, ViaNew p live response (base + 0x2d5c7a) (base + -0x726 + 262) low 1 buf entry s →
    Number.Allocation live p buf → s.pc = base + -0x1f76 → s.regs 4 = low + 128#64 →
    readLE s.mem (s.regs 4) 8 = base + 1174 →
    StackMove.Runtime p (owned live buf) response (base + -0x1f76) (low + 32) s

/-- The two mapped requests share one allocator with distinct links,
stack pointers and sizes. -/
def Both (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (base low buf fresh : Word) (s t : State) : Prop :=
  ∃ mid, ViaNew p live response (base + 0x2d5c7a) (base + -0x726 + 262) low 1 buf s mid ∧
    ViaNew p (owned live buf) response (base + 0x2d5c7a) (base + -0x1f76 + 400)
      (low + 32) 24 fresh mid t

private theorem canonical {a : Word} {n : Nat} {permit : Word → Prop}
    (span : UserSpan permit a n) (pos : 0 < n) : a.toNat < 2 ^ 47 := by
  simpa using (span.2 0 pos).1

set_option maxHeartbeats 700000 in
-- Compose the second call and the two complete traces around operator new.
/-- The linked call after serialization moves the new byte vector into
the stack and clears its temporary header before returning to EvalScript. -/
theorem insert (pos : 0 < n) (bound : n ≤ 16)
    (code : Mapped base dispatch m) (ex : UserSpan p.executable base dispatch.size)
    (safe : Stable live base low (r 5 + -1488) stack fs (r 5 + -1680))
    (env : StackMove.Inputs p live (pushLink m low (base + 1174))
      (arguments r low stack (r 5 + -1488)) (base + -0x1f76) (low + 32) fs canary)
    (empty : Output.Header m stack 0 0 0)
    (spEq : r 4 = low + 136) (push : UserSpan p.writable (r 4 - 8) 8)
    (read : UserSpan p.readable (r 5 + -1680) 8) (arg : readLE m (r 5 + -1680) 8 = stack)
    (runtime : SecondRuntime p live response base low ⟨base + 0, r, f, m, fs⟩)
    (path : ViaNew p live response (base + 0x2d5c7a) (base + -0x726 + 262) low 1 buf
      ⟨base + 0, r, f, m, fs⟩ s)
    (ready : Serialized p live base low fs r m n buf s) :
    ∃ t fresh, Both p live response base low buf fresh ⟨base + 0, r, f, m, fs⟩ t ∧
      Placed p live (base + 1174) low stack fs r m n buf fresh t := by
  obtain ⟨pc, rs, flags, mem, thread⟩ := s
  have dest := ready.1
  have tls := ready.2.1
  dsimp only at dest tls
  subst pc thread
  have ⟨_, _, held, byte, payload, unchanged⟩ := ready
  dsimp only at held payload unchanged
  have entry := unchanged.mapped safe.handler code
  have target := canonical env.exec (by decide +kernel)
  have top := held.2.1
  have bp := held.2.2.1
  obtain ⟨_, ⟨addr, regs, f', heap, seg⟩, run, site, keepTLS, cur, dst, src, stored, kept⟩ :=
    callMove (f := flags) (fs := fs) (r := rs) entry (bp.symm ▸ read) (top.symm ▸ push)
      target ex
  dsimp only at site keepTLS cur dst src stored kept
  subst addr seg
  have off : rs 4 - 8 = low + 128#64 := by
    rw [top, spEq, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  rw [off] at stored cur
  rw [bp, unchanged _ _ safe.argSlot, arg] at dst
  rw [held.1] at src
  subst heap
  have layout := moveInputs (buf := buf) env safe unchanged cur dst src
  have first := path.append run
  have second := runtime buf _ first byte rfl cur (by
    dsimp only
    rw [cur]
    exact Scan.read_eight ..)
  have blank : Output.Header (pushLink mem low (base + 1174)) (regs 7) 0 0 0 := by
    rw [dst]
    apply empty.after
    intro i hi
    have field := safe.empty.field i 8 hi
    rw [pushLink_read field.2.1, unchanged _ _ field]
  have input : Output.Header (pushLink mem low (base + 1174)) (regs 6) buf (buf + 1) (buf + 1) := by
    rw [src]
    have h := payload.1
    rw [one pos bound] at h
    apply h.after
    intro i hi
    exact push_after (env.source.2.2.2.flip.field i 8 hi) _
  obtain ⟨call, back, steps, location, image, valid, rsp, ret, size, reply, resume,
      before, t, after, _, step, done⟩ :=
    StackMove.returns_first layout blank input second
  have alloc : call.pc = base + 0x2d5c7a := by rw [location, BitVec.add_assoc]; rfl
  refine ⟨t, back.regs 0,
    ⟨_, first, call, back, steps, alloc, image, valid, rsp, ret, size, reply, resume, rfl,
      after.tail step⟩, ?_⟩
  exact moved pos bound env ready cur spEq dst src kept done

end BtcLean.Impl.ISA.X86.Eval.Numeric
