import BtcLean.Impl.ISA.Core.Relocated
import BtcLean.Impl.ISA.RV64.StackCopyMove

/-!
  # Moving earlier elements into the growing RV64 stack

  On a push at the end of a full stack the linked helper constructs
  the new element first. It moves the previous headers into the space
  before that element. This proof stops before the old allocation
  is released.

  Checked claims:
  * The new element's end pointer advances before the first relocation.
  * Each iteration copies three pointers and advances both cursors.
  * For one to 1,000 slots, all earlier headers move in order.
    The loop writes only inside the selected destination prefix.
-/

namespace BtcLean.Impl.ISA.RV64.StackCopy

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 8192

variable {p : Permissions} {r regs : Nat → Word} {m : Memory}
  {base sp guard beginPtr endPtr capacity dest slot ptr : Word} {n : Nat}

private theorem writeSlot {a v pc : Word} {post : State → Prop}
    (ex : TextAccess p base coreRV64StackCopy.size)
    (ok : DataAccess p.writable a 8)
    (mapped : Text.Mapped base coreRV64StackCopy m)
    (run : Text.Mapped base coreRV64StackCopy (store64 m a v) →
      CheckedArrives p ⟨pc, regs, store64 m a v⟩ post) :
    DataAccess p.writable a 8 ∧ CheckedArrives p ⟨pc, regs, store64 m a v⟩ post := by
  refine ⟨ok, run ?_⟩
  intro i hi
  exact (ok.2.store_outside (p.protectedCode _ (ex.2.2 i hi)) m v).trans (mapped i hi)

private theorem firstWord {a : Word} {allow : Word → Prop}
    (h : Span allow a 24) (aligned : a.toNat % 8 = 0) :
    DataAccess allow a 8 := by
  exact ⟨aligned, by simpa using h.field 0 8 (by decide)⟩

local macro "fieldWrite " ex:ident access:ident aligned:ident : tactic =>
  `(tactic|
    (apply writeSlot $ex
     · first
       | exact Spend.rvSlot $access $aligned (by decide) (by decide) (by decide)
       | exact firstWord $access $aligned
     · assumption
     intro now
     rv_block now))

/-- The helper carries the old range and stack object, the new
allocation and the two cursors for the current header. -/
def Moving (sp guard beginPtr endPtr capacity dest src out : Word)
    (r regs : Nat → Word) : Prop :=
  Kept sp guard r regs ∧ regs 8 = endPtr ∧ regs 9 = capacity ∧ regs 18 = beginPtr ∧
    regs 19 = r 10 ∧ regs 20 = dest ∧ regs 22 = endPtr ∧ regs 15 = src ∧ regs 14 = out

/-- The relocation copies the end, capacity and start pointers in that order. -/
def moved (m : Memory) (src out : Word) : Memory :=
  store64 (store64 (store64 m (out + 8) (readLE m (src + 8) 8))
    (out + 16) (readLE m (src + 16) 8)) out (readLE m src 8)

/-- With a nonempty old range the constructor commits the new
element before beginning to move the old headers. -/
theorem beginMove (mapped : Text.Mapped base coreRV64StackCopy m)
    (space : Span p.writable slot 24) (fa : slot.toNat % 8 = 0)
    (different : beginPtr ≠ endPtr)
    (held : CopyingAt sp guard beginPtr endPtr capacity dest slot ptr n r regs)
    (ex : TextAccess p base coreRV64StackCopy.size) :
    CheckedArrives p ⟨base + 196, regs, m⟩ (fun t =>
      t.pc = base + 210 ∧ Moving sp guard beginPtr endPtr capacity dest beginPtr dest r t.regs ∧
      t.mem = store64 m (slot + 8) (ptr + word n)) := by
  obtain ⟨keep, last, cap, old, dst, saved, point, whereAt, start, len, limit⟩ := held
  rv_block mapped
  rw [whereAt, start, len]
  have ok : DataAccess p.writable (slot + 8) 8 :=
    Spend.rvSlot space fa (by decide) (by decide) (by decide)
  refine ⟨ok, ?_⟩
  have ready : Text.Mapped base coreRV64StackCopy
      (store64 m (slot + 8) (ptr + word n)) := by
    intro i hi
    exact (ok.2.store_outside (p.protectedCode _ (ex.2.2 i hi)) m _).trans (mapped i hi)
  rv_block ready
  rw [old, point, ite_eq_right (by simp [different])]
  rv_block ready 210
  exact ⟨_, .refl, rfl, ⟨keep, last, cap, old, dst, saved, point, old, saved⟩, rfl⟩

/-- The loop copies one header. -/
theorem moveOne {src out : Word}
    (mapped : Text.Mapped base coreRV64StackCopy m)
    (space : Span p.writable out 24) (fa : out.toNat % 8 = 0)
    (read : Span p.readable src 24) (sa : src.toNat % 8 = 0)
    (held : Moving sp guard beginPtr endPtr capacity dest src out r regs)
    (ex : TextAccess p base coreRV64StackCopy.size) :
    CheckedArrives p ⟨base + 210, regs, m⟩ (fun t =>
      t.pc = (if src + 24 ≠ endPtr then base + 210 else base + 230) ∧
      Moving sp guard beginPtr endPtr capacity dest (src + 24) (out + 24) r t.regs ∧
      t.mem = moved m src out) := by
  obtain ⟨keep, last, cap, firstPtr, dst, saved, point, old, fresh⟩ := held
  rv_block mapped
  rw [old, fresh]
  refine ⟨Spend.rvSlot read sa (by decide) (by decide) (by decide),
    Spend.rvSlot read sa (by decide) (by decide) (by decide), firstWord read sa, ?_⟩
  fieldWrite ex space fa
  iterate 2
    rw [fresh]
    fieldWrite ex space fa
  rw [old, fresh, point]
  refine ⟨_, .refl, ?_, ⟨keep, last, cap, firstPtr, dst, saved, point, rfl, rfl⟩, rfl⟩
  simp only [bne_iff_ne]
  split <;> rfl

variable {heap : Memory} {src out : Word} {i count : Nat}

private theorem moved_frame (m : Memory) (src out : Word) :
    Scan.Framed m (moved m src out) out 24 := by
  unfold moved
  conv => arg 2; arg 2; rw [← show out + 0 = out from BitVec.add_zero _]
  iterate 3 apply Scan.Framed.write (by decide)
  exact fun _ _ _ => rfl

private theorem moved_header {a b c : Word} (head : Output.Header m src a b c) :
    Output.Header (moved m src out) out a b c := by
  have zero (m : Memory) (v : Word) : store64 m out v = store64 m (out + 0) v := by simp
  unfold moved Output.Header
  rw [zero]
  conv => lhs; arg 1; arg 2; rw [← show out + 0 = out from BitVec.add_zero _]
  simp (disch := decide) only [store64, DisjointRead.read_field, Scan.read_eight]
  exact head


private theorem alignedSlot (a : Word) (align : a.toNat % 8 = 0) (i : Nat) :
    (a + word (24 * i)).toNat % 8 = 0 := by
  rw [BitVec.toNat_add, word, BitVec.toNat_ofNat,
    Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2 ^ 64)]
  rw [Nat.add_mod, align, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2 ^ 64),
    Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (by decide : 8 ∣ 24) (Nat.dvd_mul_right 24 i))]

/-- Each iteration advances both cursors by 24 bytes and copies
one whole vector header. The last iteration exits exactly at the
end of the source. -/
theorem relocate {heap : Memory} {regs : Nat → Word} {i : Nat}
    (mapped : Text.Mapped base coreRV64StackCopy heap)
    (ex : TextAccess p base coreRV64StackCopy.size)
    (read : Span p.readable beginPtr (24 * count)) (sa : beginPtr.toNat % 8 = 0)
    (write : Span p.writable dest (24 * count)) (fa : dest.toNat % 8 = 0)
    (apart : DisjointRead dest (24 * count) beginPtr (24 * count))
    (bound : count ≤ 1024) (more : i < count)
    (prev : Relocated m heap beginPtr dest i)
    (held : Moving sp guard beginPtr (beginPtr + word (24 * count)) capacity dest
      (beginPtr + word (24 * i)) (dest + word (24 * i)) r regs) :
    CheckedArrives p ⟨base + 210, regs, heap⟩ (fun t =>
      t.pc = base + 230 ∧ Moving sp guard beginPtr (beginPtr + word (24 * count)) capacity
        dest (beginPtr + word (24 * count)) (dest + word (24 * count)) r t.regs ∧
      Relocated m t.mem beginPtr dest count) := by
  obtain ⟨⟨pc, next, mem⟩, steps, branch, saved, h⟩ := moveOne mapped
    (write.field (24 * i) 24 (by omega)) (alignedSlot dest fa i)
    (read.field (24 * i) 24 (by omega)) (alignedSlot beginPtr sa i) held ex
  change pc = _ at branch
  change mem = _ at h
  rw [Relocated.advanceSlot, Relocated.advanceSlot] at saved
  rw [Relocated.advanceSlot] at branch
  have movedAll : Relocated m mem beginPtr dest (i + 1) := by
    rw [h]
    exact prev.advance apart more (bound.trans (by decide)) (moved_frame _ _ _)
      (fun _ _ _ => moved_header)
  by_cases last : i + 1 = count
  · rw [last, ite_eq_right (by simp)] at branch
    rw [last] at saved movedAll
    exact ⟨_, steps, branch, saved, movedAll⟩
  rw [ite_eq_left (mt (Relocated.sameSlot beginPtr (by omega)
    (bound.trans (by decide))).mp last)] at branch
  subst pc
  obtain ⟨w, rest, result⟩ := relocate (heap := mem) (regs := next) (i := i + 1)
    (steps.mapped mapped ex.2) ex read sa write fa apart bound
    (by omega : i + 1 < count) movedAll saved
  exact ⟨w, steps.trans rest, result⟩
termination_by count - i

/-- The complete nonempty relocation path commits the payload
length, moves every old header and leaves the new one in place. -/
theorem moveExisting (mapped : Text.Mapped base coreRV64StackCopy m)
    (ex : TextAccess p base coreRV64StackCopy.size)
    (read : Span p.readable beginPtr (24 * count)) (sa : beginPtr.toNat % 8 = 0)
    (write : Span p.writable dest (24 * (count + 1))) (fa : dest.toNat % 8 = 0)
    (apart : DisjointRead dest (24 * (count + 1)) beginPtr (24 * count))
    (pos : 0 < count) (bound : count ≤ 1000)
    (slotAt : slot = dest + word (24 * count))
    (head : Output.Header m slot ptr ptr (ptr + word n))
    (held : CopyingAt sp guard beginPtr (beginPtr + word (24 * count)) capacity dest
      slot ptr n r regs) :
    CheckedArrives p ⟨base + 196, regs, m⟩ (fun t =>
      t.pc = base + 230 ∧
      Moving sp guard beginPtr (beginPtr + word (24 * count)) capacity dest
        (beginPtr + word (24 * count)) slot r t.regs ∧
      Scan.Framed m t.mem dest (24 * (count + 1)) ∧
      Output.Header t.mem slot ptr (ptr + word n) (ptr + word n) ∧
      ∀ j, j < count → ∀ a b c,
        Output.Header m (beginPtr + word (24 * j)) a b c →
        Output.Header t.mem (dest + word (24 * j)) a b c) := by
  subst slot
  have distinct : beginPtr ≠ beginPtr + word (24 * count) := by
    simpa [word] using mt (Relocated.sameSlot beginPtr pos.le (bound.trans (by decide))).mp pos.ne
  obtain ⟨⟨pc, next, mem⟩, trace, ready, saved, endAt⟩ := beginMove mapped
    (write.field (24 * count) 24 (by omega)) (alignedSlot dest fa count) distinct held ex
  change pc = _ at ready
  subst pc
  change mem = _ at endAt
  have kept : Scan.Framed m mem (dest + word (24 * count)) 24 := by
    rw [endAt]
    exact Scan.Framed.write (by decide) (fun _ _ _ => rfl)
  have committed : Output.Header mem (dest + word (24 * count)) ptr
      (ptr + word n) (ptr + word n) := by
    rw [endAt]
    unfold Output.Header
    conv => lhs; arg 1; arg 2; rw [← show dest + word (24 * count) + 0 =
      dest + word (24 * count) from BitVec.add_zero _]
    simp (disch := decide) only [store64, DisjointRead.read_field, Scan.read_eight, true_and]
    exact ⟨by simpa using head.1, head.2.2⟩
  have start : Relocated mem mem beginPtr dest 0 :=
    ⟨fun _ _ _ => rfl, fun j hj => by omega⟩
  have smaller : Span p.writable dest (24 * count) := by
    simpa using write.field 0 (24 * count) (by omega)
  have earlier : DisjointRead dest (24 * count) beginPtr (24 * count) :=
    fun j hj => le_trans (by omega) (apart j hj)
  obtain ⟨w, run, stop, done, result⟩ := relocate
    (trace.mapped mapped ex.2) ex read sa smaller fa earlier (bound.trans (by decide)) pos start
    (by simpa [word] using saved)
  refine ⟨w, trace.trans run, stop, done, ?_, ?_, ?_⟩
  · intro a k safe
    exact (result.1 _ _ (fun j hj => le_trans (by omega) (safe j hj))).trans
      (kept _ _ (safe.storeField (24 * count) 24 (by omega)))
  · have outside : DisjointRead dest (24 * count) (dest + word (24 * count)) 24 := by
      intro j hj
      rw [BitVec.add_assoc, BitVec.add_comm dest, BitVec.add_sub_cancel,
        word, ← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega
    exact committed.after fun j hj => result.1 _ _ (outside.field j 8 hj)
  · intro j hj a b c h
    have safe := (apart.storeField (24 * count) 24 (by omega)).field (24 * j) 24 (by omega)
    exact result.2 j hj a b c (h.after fun k hk => kept _ _ (safe.field k 8 hk))

end BtcLean.Impl.ISA.RV64.StackCopy
