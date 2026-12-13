import BtcLean.Impl.ISA.X86.EvalInsert

/-!
  # A first positive number on the x86-64 interpreter stack

  The serializer and the insertion helper reuse the same caller stack
  space. The serializer needs 32 bytes below the move helper's frame.
  After it returns, the allocator may reuse those bytes. Its next call
  must protect the serialized byte. The moved vector is empty, so the
  linked interpreter branches around its deallocation.

  Checked claims:
  * Both calls preserve executable ranges included in the original live set.
  * OP_1 through OP_16 put the encoded number on an initially empty stack
    and reach the stack limit check after exactly two allocations.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Numeric

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Core

set_option maxRecDepth 65536

private def window := isa_region coreAMD64EvalScript 1094 1190

/-- The dispatch bytes through the branch around deletion of a moved vector. -/
def handler := window.val

/-- The handler starts at offset 1094 of EvalScript and includes the cleanup branch. -/
theorem handler_eq : handler = region coreAMD64EvalScript 1094 1190 := window.property

variable {live : Word → Prop} {p : Permissions} {r : Nat → Word} {s t u : State}
  {m : Memory} {a base low stack fs canary buf fresh : Word} {f : Flags} {n : Nat}
  {response : State → Option State} {code : Array (BitVec 8)}

/-- An allocation surrounded by checked instructions preserves the live executable bytes. -/
theorem ViaNew.mapped {entry link sp size ptr : Word}
    (via : ViaNew p live response entry link sp size ptr s t)
    (image : Mapped a code s.mem) (ex : UserSpan p.executable a code.size)
    (span : Span live a code.size) : Mapped a code t.mem := by
  obtain ⟨call, back, first, _, _, _, _, _, _, _, resume, _, last⟩ := via
  exact preserve last (resume.2.2.2.2.mapped span (preserve first image ex)) ex

/-- All original live executable bytes survive both allocations. -/
theorem Both.mapped (via : Both p live response base low buf fresh s t)
    (image : Mapped a code s.mem) (ex : UserSpan p.executable a code.size)
    (span : Span live a code.size) : Mapped a code t.mem := by
  obtain ⟨mid, first, second⟩ := via
  exact second.mapped (first.mapped image ex span) ex (span.mono (fun _ h => .inl h))

/-- A checked continuation preserves the two recorded allocation requests. -/
theorem Both.append (via : Both p live response base low buf fresh s t)
    (rest : CheckedTrace p t u) : Both p live response base low buf fresh s u := by
  obtain ⟨mid, first, second⟩ := via
  exact ⟨mid, first, second.append rest⟩

/-- The moved temporary has a null first pointer. The linked branch
therefore skips sized delete and reaches the stack limit check. -/
theorem cleanup (mapped : Mapped base handler m)
    (empty : Output.Header m (r 5 + -1488) 0 0 0)
    (access : UserSpan p.readable (r 5 + -1488) 8)
    (target : (base + -456).toNat < 2 ^ 47)
    (ex : UserSpan p.executable base handler.size) :
    CheckedArrives p ⟨base + 1174, r, f, m, fs⟩ (fun t =>
      t.pc = base + -456 ∧ t.fsBase = fs ∧ t.regs 7 = 0 ∧ t.mem = m ∧
      ∀ j, j ≠ 7 → t.regs j = r j) := by
  x86_block mapped
  simp only [VectorFrame.zeroAdd]
  refine ⟨access, ?_⟩
  rw [empty.1, ite_eq_left (by decide)]
  refine ⟨target, _, .refl, rfl, rfl, rfl, rfl, ?_⟩
  intro j h
  simp [put_apply, h]

/-- The serializer has a 128-byte frame. Only this call needs the lower
32 bytes in addition to the move helper's 96-byte frame. -/
def serializerLive (live : Word → Prop) (low x : Word) : Prop :=
  live x ∨ (x - low).toNat < 32

/-- A recorded allocator call preserves every smaller live set. -/
theorem ViaNew.restrict {entry link sp size ptr : Word} {outer : Word → Prop}
    (via : ViaNew p outer response entry link sp size ptr s t)
    (sub : ∀ x, live x → outer x) :
    ViaNew p live response entry link sp size ptr s t := by
  obtain ⟨call, back, path, pc, mapped, ex, top, ret, arg, reply, resume, result, rest⟩ := via
  exact ⟨call, back, path, pc, mapped, ex, top, ret, arg, reply,
    ⟨resume.1, resume.2.1, resume.2.2.1, resume.2.2.2.1, fun x h => resume.2.2.2.2 x (sub x h)⟩,
    result, rest⟩

/-- Returning from the serializer releases its extra frame space without
losing freshness of the payload or preservation of the caller's live data. -/
theorem Serialized.release
    (h : Serialized p (serializerLive live low) base low fs r m n buf t) :
    Serialized p live base low fs r m n buf t := by
  obtain ⟨pc, thread, saved, ⟨⟨nonzero, read, fresh⟩, alloc⟩, holds, keep⟩ := h
  refine ⟨pc, thread, saved, ⟨⟨nonzero, read, fresh.mono ?_⟩, alloc⟩, holds, ?_⟩
  · exact fun _ outside v => outside (.inl v)
  · exact fun a j h => keep a j ⟨h.1.mono (fun _ v => .inl v), h.2⟩

/-- For OP_1 through OP_16 the first push makes exactly two successful
allocation requests. It reaches the stack limit test with the encoded
number in a singleton stack and the temporary vector cleared. -/
theorem push (pos : 0 < n) (bound : n ≤ 16)
    (op : r 6 = BitVec.ofNat 64 (80 + n))
    (code : Mapped base handler m) (ex : UserSpan p.executable base handler.size)
    (tab : Mapped (base + 0x45e312#64) coreAMD64EvalDispatch m)
    (read : UserSpan p.readable (base + 0x45e312#64 + BitVec.ofNat 64 (4 * (n + 1))) 4)
    (spEq : r 4 = low + 136) (write : UserSpan p.writable (r 4 - 8) 8)
    (number : Number.Inputs p (serializerLive live low) (pushLink m low (base + 1159))
      (arguments r low (r 5 + -1488) (BitVec.ofNat 64 n)) (base + -0x726) low fs canary)
    (span : Span live base handler.size)
    (safe : Stable live base low (r 5 + -1488) stack fs (r 5 + -1680))
    (move : StackMove.Inputs p live (pushLink m low (base + 1174))
      (arguments r low stack (r 5 + -1488)) (base + -0x1f76) (low + 32) fs canary)
    (empty : Output.Header m stack 0 0 0)
    (slot : UserSpan p.readable (r 5 + -1680) 8) (arg : readLE m (r 5 + -1680) 8 = stack)
    (target : (base + -456).toNat < 2 ^ 47)
    (first : Number.Runtime p (serializerLive live low) response (base + -0x726) low
      ⟨base + 0, r, f, m, fs⟩)
    (second : SecondRuntime p live response base low ⟨base + 0, r, f, m, fs⟩) :
    ∃ t buf fresh, Both p live response base low buf fresh ⟨base + 0, r, f, m, fs⟩ t ∧
      Placed p live (base + -456) low stack fs r m n buf fresh t ∧ t.regs 7 = 0 := by
  have startCode : Mapped base dispatch m := by
    have h := region_mapped code 0 1174
    rw [show BitVec.ofNat 64 0 = 0#64 by rfl, BitVec.add_zero] at h
    exact h
  have access : UserSpan p.executable base dispatch.size := by
    have h := ex.field 0 1174 (by decide +kernel)
    rw [show BitVec.ofNat 64 0 = 0#64 by rfl, BitVec.add_zero] at h
    exact h
  obtain ⟨mid, buf, via, ready⟩ :=
    serialize pos bound op startCode access tab read spEq write number first
  obtain ⟨⟨pc, rs, flags, out, thread⟩, fresh, path, dest, tls, regs, byte, alloc,
      clear, header, contents, kept⟩ :=
    insert pos bound startCode access safe move empty spEq write slot arg second
      (via.restrict (fun _ h => .inl h)) ready.release
  dsimp only at dest tls regs clear header contents kept
  subst pc thread
  have bp := regs.2.2.1
  have ptr : UserSpan p.readable (rs 5 + -1488) 8 := by
    rw [bp]
    have h : UserSpan p.readable (r 5 + -1488) 24 := move.source.2.1
    simpa using h.field 0 8 (by decide)
  have cleared : Output.Header out (rs 5 + -1488) 0 0 0 := by rw [bp]; exact clear
  obtain ⟨_, t, trace, pc, tls, zero, same, preserved⟩ :=
    cleanup (f := flags) (fs := fs) (path.mapped code ex span) cleared ptr target ex
  refine ⟨t, buf, fresh, path.append trace,
    ⟨pc, tls, ?_, byte, alloc, ?_⟩, zero⟩
  · simp (disch := decide) only [Registers, preserved]
    exact regs
  · rw [same]
    exact ⟨clear, header, contents, kept⟩

end BtcLean.Impl.ISA.X86.Eval.Numeric
