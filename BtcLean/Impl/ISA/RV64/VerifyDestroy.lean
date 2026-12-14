import BtcLean.Impl.ISA.RV64.VerifyReject
import BtcLean.Impl.ISA.RV64.GetOpRuntime
import BtcLean.Impl.ISA.Core.Output

/-!
  # RV64 destruction of main stack elements

  After choosing its verdict the verifier destroys the copied stack
  and then the main stack. Here the copy has no allocation. Each
  element owns either no buffer or one buffer of known capacity.

  Checked claims:
  * When a buffer exists the first release passes its pointer and capacity.
  * An empty element with no backing allocation skips the first release.
  * The loop advances by 24 bytes until it reaches the end iterator.
  * The outer release passes the original vector address and capacity.
  * The verdict, stack pointer and guard register survive to each request.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages

set_option maxRecDepth 65536

variable {p : Permissions} {r regs : Nat → Word} {m : Memory}
  {base sp guard verdict buf cap fresh : Word}

/-- Both destructor calls reach the same pinned sized delete symbol. -/
theorem releaseLocation (bias : Word) :
    bias + coreRV64VerifyScriptBase + 0x20926c = bias + coreRV64SizedDeleteBase := by
  rw [BitVec.add_assoc]
  rfl

/-- The verifier's remaining live registers include the verdict in s5. -/
def Leaving (r : Nat → Word) (sp guard verdict : Word) (regs : Nat → Word) : Prop :=
  regs 2 = sp ∧ regs 3 = r 3 ∧ regs 4 = r 4 ∧ regs 24 = guard ∧ regs 21 = verdict

/-- A single allocated element occupies the whole main stack vector. -/
def Single (m : Memory) (sp fresh : Word) : Prop :=
  readLE m (sp + 56) 8 = fresh ∧ readLE m (sp + 64) 8 = fresh + 24 ∧
  readLE m (sp + 72) 8 = fresh + 24

/-- A one-element stack header supplies all three verifier slots. -/
theorem singleHeader (h : Output.Header m (sp + 56) fresh (fresh + 24) (fresh + 24)) :
    Single m sp fresh := by
  obtain ⟨a, b, c⟩ := h
  rw [BitVec.add_assoc] at b c
  exact ⟨a, b, c⟩

/-- At the main stack destructor the verifier reads the first
element and branches on its payload pointer. -/
theorem destroyFirst {endPtr : Word} (mapped : Text.Mapped base part m)
    (access : Span p.readable sp 720) (aligned : sp.toNat % 8 = 0)
    (state : Leaving r sp guard verdict regs)
    (begin : readLE m (sp + 56) 8 = fresh) (finish : readLE m (sp + 64) 8 = endPtr)
    (more : fresh ≠ endPtr) (read : DataAccess p.readable fresh 8)
    (value : readLE m fresh 8 = buf) (ex : TextAccess p base part.size) :
    CheckedArrives p ⟨base + 424, regs, m⟩ (fun t =>
      t.pc = (if buf = 0 then base + 448 else base + 436) ∧ t.mem = m ∧
      Leaving r sp guard verdict t.regs ∧ t.regs 8 = fresh ∧ t.regs 9 = endPtr ∧
      t.regs 10 = buf) := by
  obtain ⟨top, gp, tp, key, result⟩ := state
  rv_block mapped
  rw [top, begin, finish, ite_eq_right (by simpa using more)]
  iterate 2 refine ⟨Spend.rvSlot access aligned (by decide) (by decide) (by decide), ?_⟩
  rv_block mapped
  rw [value]
  refine ⟨read, _, .refl, ?_, rfl, ⟨top, gp, tp, key, result⟩, rfl, rfl, rfl⟩
  simp only [beq_iff_eq]
  rfl

/-- When another entry follows, the destructor advances one slot
and reads its buffer pointer before choosing whether to release it. -/
theorem destroyNext {endPtr : Word} (mapped : Text.Mapped base part m)
    (state : Leaving r sp guard verdict regs)
    (item : regs 8 = fresh) (stop : regs 9 = endPtr) (more : fresh + 24 ≠ endPtr)
    (read : DataAccess p.readable (fresh + 24) 8)
    (value : readLE m (fresh + 24) 8 = buf) (ex : TextAccess p base part.size) :
    CheckedArrives p ⟨base + 448, regs, m⟩ (fun t =>
      t.pc = (if buf = 0 then base + 448 else base + 436) ∧ t.mem = m ∧
      Leaving r sp guard verdict t.regs ∧ t.regs 8 = fresh + 24 ∧ t.regs 9 = endPtr ∧
      t.regs 10 = buf) := by
  rv_block mapped
  rw [item, stop, ite_eq_left (by simpa using Ne.symm more)]
  rv_block mapped
  rw [value]
  refine ⟨read, _, .refl, ?_, rfl, state, rfl, stop, rfl⟩
  simp only [beq_iff_eq]
  rfl

/-- For a singleton the first slot also determines the end iterator. -/
theorem destroyMain (mapped : Text.Mapped base part m)
    (access : Span p.readable sp 720) (aligned : sp.toNat % 8 = 0)
    (state : Leaving r sp guard verdict regs)
    (stack : Single m sp fresh) (read : DataAccess p.readable fresh 8)
    (value : readLE m fresh 8 = buf) (ex : TextAccess p base part.size) :
    CheckedArrives p ⟨base + 424, regs, m⟩ (fun t =>
      t.pc = (if buf = 0 then base + 448 else base + 436) ∧ t.mem = m ∧
      Leaving r sp guard verdict t.regs ∧ t.regs 8 = fresh ∧ t.regs 9 = fresh + 24 ∧
      t.regs 10 = buf) := by
  exact destroyFirst mapped access aligned state stack.1 stack.2.1 (by simp) read value ex

/-- When the saved stack is empty, cleanup enters the main stack
destructor without changing the verdict or any memory. -/
theorem skipCopy (mapped : Text.Mapped base part m)
    (state : Leaving r sp guard verdict regs) (empty : regs 23 = 0) (finish : regs 22 = 0)
    (ex : TextAccess p base part.size) :
    CheckedArrives p ⟨base + 380, regs, m⟩ (fun t =>
      t.pc = base + 424 ∧ t.mem = m ∧ Leaving r sp guard verdict t.regs) := by
  rv_block mapped
  rw [finish, empty, ite_eq_left (by decide)]
  rv_block mapped
  rw [empty, ite_eq_left (by decide)]
  exact ⟨_, .refl, rfl, rfl, state⟩

/-- The verifier skips the empty copy and reads the buffer pointer
from the single allocated element of the main stack. -/
theorem destroyOne (mapped : Text.Mapped base part m)
    (access : Span p.readable sp 720) (aligned : sp.toNat % 8 = 0)
    (state : Leaving r sp guard verdict regs) (empty : regs 23 = 0) (finish : regs 22 = 0)
    (stack : Single m sp fresh) (read : DataAccess p.readable fresh 8)
    (value : readLE m fresh 8 = buf) (ex : TextAccess p base part.size) :
    CheckedArrives p ⟨base + 380, regs, m⟩ (fun t =>
      t.pc = (if buf = 0 then base + 448 else base + 436) ∧ t.mem = m ∧
      Leaving r sp guard verdict t.regs ∧ t.regs 8 = fresh ∧ t.regs 9 = fresh + 24 ∧
      t.regs 10 = buf) := by
  have skip := skipCopy mapped state empty finish ex
  obtain ⟨⟨pc, rs, heap⟩, first, dest, same, leaving⟩ := skip
  dsimp only at dest same leaving
  subst pc heap
  obtain ⟨t, path, result⟩ :=
    destroyMain mapped access aligned leaving stack read value ex
  exact ⟨t, first.trans path, result⟩

/-- The sized delete call carries its allocation address, byte count
and distinct return link. No stores precede the transfer. -/
def DeleteAt (base link ptr size : Word) (m : Memory) (t : State) : Prop :=
  t.pc = base + 0x20926c ∧ t.regs 1 = base + link ∧ t.regs 10 = ptr ∧
  t.regs 11 = size ∧ t.mem = m

/-- With a non-null buffer the verifier computes the byte count from
the stored capacity pointer and calls sized delete. -/
theorem dropPayloadAt {endPtr : Word} (mapped : Text.Mapped base part m)
    (state : Leaving r sp guard verdict regs)
    (item : regs 8 = fresh) (stop : regs 9 = endPtr) (ptr : regs 10 = buf)
    (read : DataAccess p.readable (fresh + 16) 8)
    (limit : readLE m (fresh + 16) 8 = buf + cap)
    (ex : TextAccess p base part.size) :
    CheckedArrives p ⟨base + 436, regs, m⟩ (fun t =>
      DeleteAt base 448 buf cap m t ∧ Leaving r sp guard verdict t.regs ∧
      t.regs 8 = fresh ∧ t.regs 9 = endPtr) := by
  rv_block mapped
  rw [item, ptr, limit, BitVec.add_comm buf, BitVec.add_sub_cancel]
  refine ⟨read, _, .refl, ⟨?_, rfl, ptr, rfl, rfl⟩, ?_, item, stop⟩
  · simp only [BitVec.reduceAdd]
    exact Guard.aligned_add ex.1 (by decide)
  · exact state

/-- With a non-null buffer the verifier computes the byte count from
the stored capacity pointer and calls sized delete. -/
theorem dropPayload (mapped : Text.Mapped base part m)
    (state : Leaving r sp guard verdict regs)
    (item : regs 8 = fresh) (stop : regs 9 = fresh + 24) (ptr : regs 10 = buf)
    (read : DataAccess p.readable (fresh + 16) 8)
    (limit : readLE m (fresh + 16) 8 = buf + cap)
    (ex : TextAccess p base part.size) :
    CheckedArrives p ⟨base + 436, regs, m⟩ (fun t =>
      DeleteAt base 448 buf cap m t ∧ Leaving r sp guard verdict t.regs ∧
      t.regs 8 = fresh ∧ t.regs 9 = fresh + 24) := by
  exact dropPayloadAt mapped state item stop ptr read limit ex

/-- At the end of the last slot, the verifier requests deletion of
the whole allocation using the capacity in the outer header. -/
theorem dropArray {last size : Word} (mapped : Text.Mapped base part m)
    (access : Span p.readable sp 720) (aligned : sp.toNat % 8 = 0)
    (state : Leaving r sp guard verdict regs) (start : readLE m (sp + 56) 8 = fresh)
    (limit : readLE m (sp + 72) 8 = fresh + size)
    (item : regs 8 = last) (stop : regs 9 = last + 24) (nz : fresh ≠ 0)
    (ex : TextAccess p base part.size) :
    CheckedArrives p ⟨base + 448, regs, m⟩ (fun t =>
      DeleteAt base 472 fresh size m t ∧ Leaving r sp guard verdict t.regs) := by
  rv_block mapped
  rw [item, stop, ite_eq_right (by simp)]
  rv_block mapped
  rw [state.1, start, ite_eq_right (by simpa using nz)]
  refine ⟨Spend.rvSlot access aligned (by decide) (by decide) (by decide), ?_⟩
  rv_block mapped
  rw [state.1, limit, BitVec.add_comm fresh, BitVec.add_sub_cancel]
  refine ⟨Spend.rvSlot access aligned (by decide) (by decide) (by decide),
    _, .refl, ⟨?_, rfl, rfl, rfl, rfl⟩, ?_⟩
  · simp only [BitVec.reduceAdd]
    exact Guard.aligned_add ex.1 (by decide)
  · exact state

/-- After destroying the only element, the verifier reloads the start
and limit and passes the entire 24-byte allocation to sized delete. -/
theorem dropHeader (mapped : Text.Mapped base part m)
    (access : Span p.readable sp 720) (aligned : sp.toNat % 8 = 0)
    (state : Leaving r sp guard verdict regs) (stack : Single m sp fresh)
    (item : regs 8 = fresh) (stop : regs 9 = fresh + 24) (nz : fresh ≠ 0)
    (ex : TextAccess p base part.size) :
    CheckedArrives p ⟨base + 448, regs, m⟩ (fun t =>
      DeleteAt base 472 fresh 24 m t ∧ Leaving r sp guard verdict t.regs) := by
  exact dropArray mapped access aligned state stack.1 stack.2.2 item stop nz ex

end BtcLean.Impl.ISA.RV64.Verify
