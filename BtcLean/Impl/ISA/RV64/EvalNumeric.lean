import BtcLean.Impl.ISA.RV64.EvalInsert

/-!
  # A first positive number on the RV64 interpreter stack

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

namespace BtcLean.Impl.ISA.RV64.Eval.Numeric

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Core

set_option maxRecDepth 65536

private def window := isa_region coreRV64EvalScript 1318 128

/-- The dispatch bytes through the branch around deletion of a moved vector. -/
def handler := window.val

/-- The handler starts at offset 1318 of EvalScript and includes the cleanup branch. -/
theorem handler_eq : handler = region coreRV64EvalScript 1318 128 := window.property

variable {live : Word → Prop} {p : Permissions} {r : Nat → Word} {s t u : State}
  {m : Memory} {a base low guard canary buf fresh : Word} {n : Nat}
  {response : State → Option State} {code : Array (BitVec 8)}

/-- An allocation surrounded by checked instructions preserves the live executable bytes. -/
theorem ViaNew.mapped {entry link sp size ptr : Word}
    (via : ViaNew p live response entry link sp size ptr s t)
    (image : Text.Mapped a code s.mem) (ex : TextAccess p a code.size)
    (span : Span live a code.size) : Text.Mapped a code t.mem := by
  obtain ⟨call, back, first, _, _, _, _, _, _, _, resume, _, last⟩ := via
  exact last.mapped (resume.2.2.mapped span (first.mapped image ex.2)) ex.2

/-- All original live executable bytes survive both allocations. -/
theorem Both.mapped (via : Both p live response base low buf fresh s t)
    (image : Text.Mapped a code s.mem) (ex : TextAccess p a code.size)
    (span : Span live a code.size) : Text.Mapped a code t.mem := by
  obtain ⟨mid, first, second⟩ := via
  exact second.mapped (first.mapped image ex span) ex (span.mono (fun _ h => .inl h))

/-- A checked continuation preserves the two recorded allocation requests. -/
theorem Both.append (via : Both p live response base low buf fresh s t)
    (rest : CheckedTrace p t u) : Both p live response base low buf fresh s u := by
  obtain ⟨mid, first, second⟩ := via
  exact ⟨mid, first, second.append rest⟩

/-- The load sees the null start pointer of the moved temporary. The branch
reaches the stack limit check without calling delete or changing memory. -/
theorem cleanup (mapped : Text.Mapped base handler m)
    (empty : Output.Header m (r 2 + 360) 0 0 0)
    (access : DataAccess p.readable (r 2 + 360) 8) (ex : TextAccess p base handler.size) :
    CheckedArrives p ⟨base + 122, r, m⟩ (fun t =>
      t.pc = base + -858 ∧ t.regs 10 = 0 ∧ t.mem = m ∧ ∀ j, j ≠ 10 → t.regs j = r j) := by
  rv_block mapped
  refine ⟨access, ?_⟩
  rw [empty.1, ite_eq_left (by decide)]
  refine ⟨_, .refl, rfl, rfl, rfl, ?_⟩
  intro j ne
  simp [put_apply, ne]

/-- The serializer has a 144-byte frame. Only this call needs the lower
32 bytes in addition to the move helper's 112-byte frame. -/
def serializerLive (live : Word → Prop) (low x : Word) : Prop :=
  live x ∨ (x - low).toNat < 32

/-- A recorded allocator call preserves every smaller live set. -/
theorem ViaNew.restrict {entry link sp size ptr : Word} {outer : Word → Prop}
    (via : ViaNew p outer response entry link sp size ptr s t)
    (sub : ∀ x, live x → outer x) :
    ViaNew p live response entry link sp size ptr s t := by
  obtain ⟨call, back, path, pc, mapped, ex, top, ret, arg, reply, resume, result, rest⟩ := via
  exact ⟨call, back, path, pc, mapped, ex, top, ret, arg, reply,
    ⟨resume.1, resume.2.1, fun x h => resume.2.2 x (sub x h)⟩, result, rest⟩

/-- Returning from the serializer releases its extra frame space without
losing freshness of the payload or preservation of the caller's live data. -/
theorem Serialized.release
    (h : Serialized p (serializerLive live low) base low r m n buf t) :
    Serialized p live base low r m n buf t := by
  obtain ⟨pc, vec, saved, ⟨⟨nonzero, read, fresh⟩, alloc⟩, holds, keep⟩ := h
  refine ⟨pc, vec, saved, ⟨⟨nonzero, read, fresh.mono ?_⟩, alloc⟩, holds, ?_⟩
  · exact fun _ outside v => outside (.inl v)
  · exact fun a j h => keep a j ⟨h.1.mono (fun _ v => .inl v), h.2⟩

/-- On the first push the linked interpreter executes the table dispatch,
the serializer and the stack insertion. It reaches the stack limit check
with one element holding exactly the encoded number. -/
theorem push (pos : 0 < n) (bound : n ≤ 16)
    (op : r 11 = BitVec.ofNat 64 (80 + n))
    (code : Text.Mapped base handler m) (ex : TextAccess p base handler.size)
    (tab : Text.Mapped (base + 0x365c6e#64) coreRV64EvalDispatch m)
    (read : DataAccess p.readable (base + 0x365c6e#64 + BitVec.ofNat 64 (4 * (n + 1))) 4)
    (number : Number.Inputs p (serializerLive live low) m
      (arguments r (base + 114) (r 2 + 360) (BitVec.ofNat 64 n))
      (base + -0x732) low guard canary)
    (span : Span live base handler.size)
    (safe : Stable live base low (r 2 + 360) (r 9) guard)
    (move : StackMove.Inputs p live m (arguments r (base + 122) (r 9) (r 2 + 360))
      (base + -0x1a28) (low + 32) guard canary)
    (empty : Output.Header m (r 9) 0 0 0)
    {site : Word} (first : FirstRuntime p (serializerLive live low) response base low r m site)
    (second : SecondRuntime p live response base low r m site)
    (entry : NumberEntry base site r := by exact .inl rfl) :
    ∃ t buf fresh, Both p live response base low buf fresh ⟨site, r, m⟩ t ∧
      Placed p live (base + -858) low r m n buf fresh t ∧ t.regs 10 = 0 := by
  have startCode : Text.Mapped base dispatch m := by
    have h := region_mapped code 0 122
    rw [show BitVec.ofNat 64 0 = 0#64 by rfl, BitVec.add_zero] at h
    exact h
  have access : TextAccess p base dispatch.size := by
    refine ⟨ex.1, ?_⟩
    simpa using ex.2.field 0 dispatch.size (by decide)
  obtain ⟨mid, buf, via, ready⟩ :=
    serialize pos bound op startCode access tab read number first entry
  obtain ⟨⟨pc, rs, out⟩, fresh, path, target, slot, regs, byte, alloc, clear, header,
    contents, kept⟩ := insert pos bound startCode access safe move empty second
      (via.restrict (fun _ h => .inl h)) ready.release
  dsimp only at target slot regs clear header contents kept
  subst pc
  have sp := regs 2 (by decide)
  have ptr : DataAccess p.readable (rs 2 + 360) 8 := by
    rw [sp]
    refine ⟨move.source.2.2.2.1, ?_⟩
    simpa [arguments] using move.source.2.1.field 0 8 (by decide)
  have cleared : Output.Header out (rs 2 + 360) 0 0 0 := by rw [sp]; exact clear
  obtain ⟨t, trace, pc, zero, same, preserved⟩ :=
    cleanup (path.mapped code ex span) cleared ptr ex
  refine ⟨t, buf, fresh, path.append trace,
    ⟨pc, (preserved 8 (by decide)).trans slot, ?_, byte, alloc, ?_⟩, zero⟩
  · intro j hj
    have ne : j ≠ 10 := by rintro rfl; exact absurd hj (by decide)
    exact (preserved j ne).trans (regs j hj)
  · rw [same]
    exact ⟨clear, header, contents, kept⟩

end BtcLean.Impl.ISA.RV64.Eval.Numeric
