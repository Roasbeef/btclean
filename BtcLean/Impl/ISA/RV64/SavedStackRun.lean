import BtcLean.Impl.ISA.RV64.SavedStackCopy

/-!
  # btcd's getStack on RV64

  Step saves the stack of a P2SH unlocking script with getStack. The function
  allocates an array of slice headers and copies the headers into it.

  Checked claims:
  * The function asks makeslice for one header per stack item.
  * After the reply it returns the new array with the headers in stack order.
-/

namespace BtcLean.Impl.ISA.RV64.SavedStack

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {st data q f ra : Word} {n : Nat}

/-- The words that getStack saves in its frame of 40 bytes and in the argument
slot above it. -/
structure Saved (m heap : Memory) (f ra st : Word) (n : Nat) : Prop where
  /-- Only the frame and the argument slot change. -/
  frame : Framed m heap f 56
  /-- The return link. -/
  link : readLE heap f 8 = ra
  /-- The number of items. -/
  count : readLE heap (f + 32) 8 = word n
  /-- The stack object. -/
  arg : readLE heap (f + 48) 8 = st

/-- The call to makeslice for `n` headers. -/
structure Request (m : Memory) (f ra st g : Word) (n : Nat) (s : State) : Prop where
  /-- The entry of makeslice. -/
  pc : s.pc = btcdRV64MakeSliceBase
  /-- The return address in getStack. -/
  link : s.regs 1 = btcdRV64GetStackBase + 56
  /-- The stack pointer. -/
  stack : s.regs 2 = f
  /-- The goroutine. -/
  thread : s.regs 27 = g
  /-- The element type. -/
  elem : s.regs 10 = btcdRV64ByteSliceTypeBase
  /-- The length and the capacity. -/
  size : s.regs 11 = word n ∧ s.regs 12 = word n
  /-- The frame. -/
  saved : Saved m s.mem f ra st n

theorem request (mapped : Mapped btcdRV64GetStackBase btcdRV64GetStack m)
    (ex : TextAccess p btcdRV64GetStackBase btcdRV64GetStack.size)
    (safe : DisjointRead f 56 btcdRV64GetStackBase btcdRV64GetStack.size)
    (jump : Mapped btcdRV64MakeSliceTrampolineBase btcdRV64MakeSliceTrampoline m)
    (jumpEx : TextAccess p btcdRV64MakeSliceTrampolineBase btcdRV64MakeSliceTrampoline.size)
    (jumpSafe : DisjointRead f 56 btcdRV64MakeSliceTrampolineBase btcdRV64MakeSliceTrampoline.size)
    (write : Span p.writable f 56) (align : f.toNat % 8 = 0)
    (stack : r 2 = f + 40) (guard : DataAccess p.readable (r 27 + 16) 8)
    (room : (readLE m (r 27 + 16) 8).toNat < (f + 40).toNat)
    (arg : r 10 = st) (record : DataAccess p.readable (st + 8) 8)
    (count : readLE m (st + 8) 8 = word n) (away : DisjointRead f 56 (st + 8) 8)
    (few : n < 2 ^ 31) :
    CheckedArrives p ⟨btcdRV64GetStackBase, r, m⟩ (Request m f (r 1) st (r 27) n) := by
  have pc : btcdRV64GetStackBase = btcdRV64GetStackBase + 0 := (BitVec.add_zero _).symm
  rw [pc]
  rv_window mapped ex
  refine ⟨guard, ?_⟩
  rw [stack]
  rw [ite_eq_left (by rw [decide_eq_true_iff]; exact room)]
  rv_window mapped ex
  simp only [stack, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd, store64]
  refine ⟨Spend.rvSlot write align (by decide) (by decide) (by decide), ?_⟩
  have image := mapped.afterStore 8 (r 1) (safe.storeField 0 8 (by decide))
  rv_window image ex
  simp only [stack, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.rvSlot write align (by decide) (by decide) (by decide), ?_⟩
  rw [store64_twice]
  rv_window image ex
  simp only [store64]
  refine ⟨Spend.rvSlot write align (by decide) (by decide) (by decide), ?_⟩
  have second := image.afterStore 8 (r 10) (safe.storeField 48 8 (by decide))
  rv_window second ex
  have kept : Framed m (storeLE 8 (storeLE 8 m (f + 0) (r 1)) (f + 48) (r 10)) f 56 :=
    Framed.write (by decide) (Framed.write (by decide) (fun _ _ _ => rfl))
  simp only [arg] at kept ⊢
  refine ⟨record, ?_⟩
  have size : readLE (storeLE 8 (storeLE 8 m (f + 0) (r 1)) (f + 48) st) (st + 8) 8 = word n :=
    (kept _ _ away).trans count
  simp only [BitVec.ofNat_eq_ofNat] at size ⊢
  rw [size, narrow few]
  refine ⟨Spend.rvSlot write align (by decide) (by decide) (by decide), ?_⟩
  simp only [arg, store64] at second ⊢
  have third := second.afterStore 8 (word n) (safe.storeField 32 8 (by decide))
  rv_window third ex
  have frame : Framed m (storeLE 8 (storeLE 8 (storeLE 8 m (f + 0) (r 1)) (f + 48) st) (f + 32)
      (word n)) f 56 := Framed.write (by decide) kept
  have linked := frame.mapped jumpSafe jump
  change CheckedArrives p ⟨btcdRV64MakeSliceTrampolineBase, _, _⟩ _
  rw [show f + 0 = f from BitVec.add_zero f] at frame
  rv_block linked
  refine ⟨_, .refl, rfl, rfl, by simp [put_apply], rfl, rfl, ⟨rfl, rfl⟩, frame, ?_, ?_, ?_⟩
  · have saved : readLE (storeLE 8 (storeLE 8 (storeLE 8 m (f + 0) (r 1)) (f + 48) st) (f + 32)
        (word n)) (f + 0) 8 = r 1 := by
      simp (disch := decide) only [DisjointRead.read_field, Scan.read_eight]
    simpa using saved
  · simp only [Scan.read_eight, BitVec.ofNat_eq_ofNat]
  simp (disch := decide) only [DisjointRead.read_field, Scan.read_eight, BitVec.ofNat_eq_ofNat]

/-- What Step sees when getStack returns: the new array and its length. -/
structure Result (m : Memory) (f ra q data g : Word) (n : Nat) (t : State) : Prop where
  /-- The caller's return address. -/
  pc : t.pc = ra
  /-- The caller's stack pointer. -/
  stack : t.regs 2 = f + 40
  /-- The goroutine. -/
  thread : t.regs 27 = g
  /-- The new slice of headers. -/
  slice : t.regs 10 = q ∧ t.regs 11 = word n ∧ t.regs 12 = word n
  /-- Only the new array changes. -/
  frame : Framed m t.mem q (24 * n)
  /-- The array holds the headers in stack order. -/
  copied : Copied m t.mem q data n n

private theorem follow {s : State} {mid post : State → Prop} (run : CheckedArrives p s mid)
    (rest : ∀ t, mid t → CheckedArrives p t post) : CheckedArrives p s post := by
  obtain ⟨t, path, at_⟩ := run
  obtain ⟨u, more, done⟩ := rest t at_
  exact ⟨u, path.trans more, done⟩

/-- After the reply of makeslice getStack fills the array and returns. -/
theorem resume (mapped : Mapped btcdRV64GetStackBase btcdRV64GetStack m)
    (ex : TextAccess p btcdRV64GetStackBase btcdRV64GetStack.size)
    (own : Span p.readable f 56) (align : f.toNat % 8 = 0) (stack : r 2 = f) (new : r 10 = q)
    (link : readLE m f 8 = ra) (even : ra &&& ~~~1 = ra)
    (size : readLE m (f + 32) 8 = word n) (arg : readLE m (f + 48) 8 = st) (few : n < 2 ^ 31)
    (record : DataAccess p.readable st 8 ∧ DataAccess p.readable (st + 8) 8)
    (fields : readLE m st 8 = data ∧ readLE m (st + 8) 8 = word n)
    (flag : DataAccess p.readable btcdRV64Barrier 4) (off : readLE m btcdRV64Barrier 4 = 0)
    (source : Span p.readable data (24 * n)) (sourceAligned : data.toNat % 8 = 0)
    (target : Span p.writable q (24 * n)) (targetAligned : q.toNat % 8 = 0)
    (code : DisjointRead q (24 * n) btcdRV64GetStackBase btcdRV64GetStack.size)
    (barrier : DisjointRead q (24 * n) btcdRV64Barrier 4)
    (header : DisjointRead q (24 * n) st 8 ∧ DisjointRead q (24 * n) (st + 8) 8)
    (apart : DisjointRead q (24 * n) data (24 * n)) (away : DisjointRead q (24 * n) f 8) :
    CheckedArrives p ⟨btcdRV64GetStackBase + 56, r, m⟩ (Result m f ra q data (r 27) n) := by
  rv_window mapped ex
  simp only [stack]
  refine ⟨Spend.rvSlot own align (by decide) (by decide) (by decide),
    Spend.rvSlot own align (by decide) (by decide) (by decide), ?_⟩
  rw [size, arg, show (0 : Word) = word 0 from rfl]
  rv_window mapped ex
  rw [test (Nat.zero_le n) few]
  refine follow (copies few mapped ex record fields flag off source sourceAligned target
    targetAligned code barrier header apart n 0 _ m (by omega) (by rfl) (by rfl) (by rfl)
    (by exact new) (fun _ _ _ => rfl) fun j low high => absurd low (by omega)) ?_
  rintro ⟨pc, r1, m1⟩ ⟨at_, sp, count, out, thread, frame, copied⟩
  dsimp only at at_ sp count out thread frame copied
  subst pc
  have now := frame.mapped code mapped
  have top : r1 2 = f := sp.trans stack
  rv_window now ex
  simp only [top]
  refine ⟨by simpa using Spend.rvSlot (off := 0) own align (by decide) (by decide) (by decide), ?_⟩
  rw [(frame _ _ away).trans link, even]
  exact ⟨rfl, rfl, thread, ⟨out, count, count⟩, frame, copied⟩

end BtcLean.Impl.ISA.RV64.SavedStack
