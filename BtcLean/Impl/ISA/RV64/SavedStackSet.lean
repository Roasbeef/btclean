import BtcLean.Impl.ISA.RV64.SavedStackDrop
import BtcLean.Impl.ISA.RV64.SavedStackFill

/-!
  # btcd's setStack on RV64

  Before the redeem script runs, Step restores the saved stack with setStack.
  The function empties the stack with DropN and pushes the saved headers.

  Checked claims:
  * If the old stack is not empty and its array has room, setStack returns with
    exactly the given headers on the stack.
  * Only its frames, the array and the length of the stack change.
-/

namespace BtcLean.Impl.ISA.RV64.SavedStack

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {st data w q cap ra : Word} {n k : Nat}

/-- setStack changes only its own frame with those below it, its argument
slots, the length of the stack and the array. -/
def Refilled (m0 m : Memory) (w st q : Word) (n : Nat) : Prop :=
  ∀ a j, DisjointRead w 336 a j → DisjointRead (st + 8) 8 a j → DisjointRead q (24 * n) a j →
    readLE m a j = readLE m0 a j

private theorem single {m0 m1 : Memory} {a : Word} (eq : readLE m1 a 1 = readLE m0 a 1) :
    m1 a = m0 a := by
  rw [readByte, readByte] at eq
  simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq

/-- setStack saves its link and its arguments and calls DropN with the old
length. -/
private theorem setEnter (mapped : Mapped btcdRV64SetStackBase btcdRV64SetStack m)
    (ex : TextAccess p btcdRV64SetStackBase btcdRV64SetStack.size)
    (safe : DisjointRead w 336 btcdRV64SetStackBase btcdRV64SetStack.size)
    (stack : r 2 = w + 304) (arg : r 10 = st) (src : r 11 = data) (size : r 12 = word n)
    (own : Span p.writable w 336) (aligned : w.toNat % 8 = 0)
    (guard : DataAccess p.readable (r 27 + 16) 8)
    (room : (readLE m (r 27 + 16) 8).toNat < (w + 304).toNat)
    (record : DataAccess p.readable (st + 8) 8) (away : DisjointRead w 336 (st + 8) 8)
    (count : readLE m (st + 8) 8 = word k) :
    CheckedArrives p ⟨btcdRV64SetStackBase, r, m⟩ fun t => t.pc = btcdRV64DropNBase ∧
      t.regs 1 = btcdRV64SetStackBase + 52 ∧ t.regs 2 = w + 192 ∧ t.regs 27 = r 27 ∧
      t.regs 10 = st ∧ t.regs 11 = word k ∧ Framed m t.mem w 336 ∧
      readLE t.mem (w + 192) 8 = r 1 ∧ readLE t.mem (w + 312) 8 = st ∧
      readLE t.mem (w + 320) 8 = data ∧ readLE t.mem (w + 328) 8 = word n ∧
      readLE t.mem (w + 304) 8 = readLE m (w + 304) 8 := by
  have base : btcdRV64SetStackBase = btcdRV64SetStackBase + 0 := (plus_zero _).symm
  rw [base]
  rv_window mapped ex
  refine ⟨guard, ?_⟩
  rw [stack, ite_eq_left (by rw [decide_eq_true_iff]; exact room)]
  rv_window mapped ex
  simp only [stack, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd, store64]
  refine ⟨Spend.rvSlot own aligned (by decide) (by decide) (by decide), ?_⟩
  have image := mapped.afterStore 8 (r 1) (safe.storeField 192 8 (by decide))
  rv_window image ex
  simp only [stack, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.rvSlot own aligned (by decide) (by decide) (by decide), ?_⟩
  rw [store64_twice]
  rv_window image ex
  simp only [store64, arg]
  refine ⟨Spend.rvSlot own aligned (by decide) (by decide) (by decide), ?_⟩
  have i2 := image.afterStore 8 st (safe.storeField 312 8 (by decide))
  rv_window i2 ex
  simp only [store64, src]
  refine ⟨Spend.rvSlot own aligned (by decide) (by decide) (by decide), ?_⟩
  have i3 := i2.afterStore 8 data (safe.storeField 320 8 (by decide))
  rv_window i3 ex
  simp only [store64, size]
  refine ⟨Spend.rvSlot own aligned (by decide) (by decide) (by decide), ?_⟩
  have i4 := i3.afterStore 8 (word n) (safe.storeField 328 8 (by decide))
  have kept : Framed m (storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 m (w + 192) (r 1)) (w + 312) st)
      (w + 320) data) (w + 328) (word n)) w 336 :=
    Framed.write (by decide) (Framed.write (by decide) (Framed.write (by decide)
      (Framed.write (by decide) fun _ _ _ => rfl)))
  rv_window i4 ex
  simp only [arg]
  refine ⟨record, ?_⟩
  have now := (kept _ _ away).trans count
  simp only [BitVec.ofNat_eq_ofNat] at now ⊢
  rw [now]
  refine ⟨_, .refl, rfl, rfl, rfl, rfl, arg, rfl, kept, ?_, ?_, ?_, Scan.read_eight _ _ _, ?_⟩ <;>
    simp (disch := decide) only [DisjointRead.read_field, Scan.read_eight]

/-- After DropN, setStack reads its arguments back, pushes the headers and
returns. -/
private theorem setFill (method : Mapped btcdRV64SetStackBase btcdRV64SetStack m)
    (ex : TextAccess p btcdRV64SetStackBase btcdRV64SetStack.size)
    (stack : r 2 = w + 192) (read : Span p.readable w 336) (aligned : w.toNat % 8 = 0)
    (link : readLE m (w + 192) 8 = ra) (even : ra &&& ~~~1 = ra)
    (slots : readLE m (w + 312) 8 = st ∧ readLE m (w + 320) 8 = data ∧
      readLE m (w + 328) 8 = word n)
    (few : n < 2 ^ 31) (space : n ≤ cap.toNat)
    (record : Span p.readable st 24 ∧ st.toNat % 8 = 0 ∧ DataAccess p.writable (st + 8) 8)
    (fields : readLE m st 8 = q ∧ readLE m (st + 8) 8 = word 0 ∧ readLE m (st + 16) 8 = cap)
    (flag : DataAccess p.readable btcdRV64Barrier 4) (off : readLE m btcdRV64Barrier 4 = 0)
    (source : Span p.readable data (24 * n)) (sourceAligned : data.toNat % 8 = 0)
    (target : Span p.writable q (24 * n)) (targetAligned : q.toNat % 8 = 0)
    (code : DisjointRead q (24 * n) btcdRV64SetStackBase btcdRV64SetStack.size ∧
      DisjointRead (st + 8) 8 btcdRV64SetStackBase btcdRV64SetStack.size)
    (barrier : DisjointRead q (24 * n) btcdRV64Barrier 4 ∧
      DisjointRead (st + 8) 8 btcdRV64Barrier 4)
    (header : DisjointRead q (24 * n) st 24)
    (away : DisjointRead q (24 * n) (w + 192) 8 ∧ DisjointRead (st + 8) 8 (w + 192) 8)
    (apart : DisjointRead q (24 * n) data (24 * n) ∧ DisjointRead (st + 8) 8 data (24 * n)) :
    CheckedArrives p ⟨btcdRV64SetStackBase + 52, r, m⟩ fun t => t.pc = ra ∧ t.regs 2 = w + 304 ∧
      t.regs 27 = r 27 ∧ readLE t.mem (st + 8) 8 = word n ∧ Filled m t.mem st q n ∧
      Placed m t.mem q data n := by
  rv_window method ex
  simp only [stack, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide),
    Spend.rvSlot read aligned (by decide) (by decide) (by decide),
    Spend.rvSlot read aligned (by decide) (by decide) (by decide), ?_⟩
  simp only [BitVec.ofNat_eq_ofNat] at slots
  rw [slots.1, slots.2.1, slots.2.2]
  rv_window method ex
  have test : (if decide ((word n).toInt ≤ (0 : Word).toInt) = true then
      btcdRV64SetStackBase + 240#64 else btcdRV64SetStackBase + 74#64) = fillTurn 0 n :=
    fillTest (Nat.zero_le n) few
  rw [test]
  refine follow (fills few space ex (fun x mem => ?_) record.2.2 ⟨fields.1, fields.2.2⟩ flag off
    source sourceAligned target targetAligned code barrier header apart n 0 _ m (by omega) method
    (by rfl) (by rfl) (by rfl) (by rfl) fields.2.1 (fun _ _ _ _ => rfl)
    fun j low => absurd low (by omega)) ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl <;>
      exact Spend.rvSlot record.1 record.2.1 (by decide) (by decide) (by decide)
  rintro ⟨pc, r1, m1⟩ ⟨at_, sp, thread, length, frame, placed⟩
  dsimp only at at_ sp thread length frame placed
  subst pc
  have now : Mapped btcdRV64SetStackBase btcdRV64SetStack m1 := fun i lt => by
    rw [← method i lt]
    exact single (frame _ 1 (code.1.field i 1 lt) (code.2.field i 1 lt))
  have top : r1 2 = w + 192 := sp.trans stack
  rv_window now ex
  simp only [top, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide), ?_⟩
  rw [(frame _ _ away.1 away.2).trans link, even]
  exact ⟨rfl, rfl, thread, length, frame, placed⟩

/-- setStack replaces a nonempty stack by `n` headers from another array. The
array of the stack has room for them, so nothing is allocated. -/
theorem setStack_run (mapped : Mapped btcdRV64SetStackBase btcdRV64SetStack m)
    (ex : TextAccess p btcdRV64SetStackBase btcdRV64SetStack.size)
    (site : Site p w st q (r 27) k) (drop : Mapped btcdRV64DropNBase btcdRV64DropN m)
    (nip : Mapped btcdRV64NipNBase btcdRV64NipN m)
    (safe : DisjointRead w 336 btcdRV64SetStackBase btcdRV64SetStack.size)
    (safeDrop : DisjointRead w 336 btcdRV64DropNBase btcdRV64DropN.size)
    (safeNip : DisjointRead w 336 btcdRV64NipNBase btcdRV64NipN.size)
    (stack : r 2 = w + 304) (arg : r 10 = st) (src : r 11 = data) (size : r 12 = word n)
    (write : Span p.writable w 336) (read : Span p.readable w 336)
    (guardAway : DisjointRead w 336 (r 27 + 16) 8)
    (room : (readLE m (r 27 + 16) 8).toNat < (w + 128).toNat) (even : r 1 &&& ~~~1 = r 1)
    (some_ : 0 < k) (old : k ≤ 1000) (few : n < 2 ^ 31) (space : n ≤ cap.toNat)
    (fields : readLE m st 8 = q ∧ readLE m (st + 8) 8 = word k ∧ readLE m (st + 16) 8 = cap)
    (away : DisjointRead w 336 st 24)
    (flag : DataAccess p.readable btcdRV64Barrier 4) (off : readLE m btcdRV64Barrier 4 = 0)
    (source : Span p.readable data (24 * n)) (sourceAligned : data.toNat % 8 = 0)
    (target : Span p.writable q (24 * n))
    (code : DisjointRead q (24 * n) btcdRV64SetStackBase btcdRV64SetStack.size ∧
      DisjointRead (st + 8) 8 btcdRV64SetStackBase btcdRV64SetStack.size)
    (barrier : DisjointRead w 336 btcdRV64Barrier 4 ∧ DisjointRead q (24 * n) btcdRV64Barrier 4 ∧
      DisjointRead (st + 8) 8 btcdRV64Barrier 4)
    (header : DisjointRead q (24 * n) st 24) (frameAway : DisjointRead q (24 * n) w 336)
    (apart : DisjointRead w 336 data (24 * n) ∧ DisjointRead q (24 * n) data (24 * n) ∧
      DisjointRead (st + 8) 8 data (24 * n)) :
    CheckedArrives p ⟨btcdRV64SetStackBase, r, m⟩ fun t => t.pc = r 1 ∧ t.regs 2 = w + 304 ∧
      t.regs 27 = r 27 ∧ readLE t.mem (st + 8) 8 = word n ∧ Refilled m t.mem w st q n ∧
      Placed m t.mem q data n ∧ readLE t.mem (w + 304) 8 = readLE m (w + 304) 8 := by
  have ordered : (w + 128).toNat ≤ (w + 192).toNat ∧ (w + 192).toNat ≤ (w + 304).toNat := by
    have := write.1
    simp only [BitVec.toNat_add, BitVec.reduceToNat]
    omega
  have low : DisjointRead (st + 8) 8 st 8 := by
    simpa using DisjointRead.atOffsets st (dst := 8) (src := 0) (width := 8) (count := 8)
      (by decide)
  have high : DisjointRead (st + 8) 8 (st + 16) 8 := DisjointRead.atOffsets st (by decide)
  have away0 : DisjointRead w 336 st 8 := by simpa using away.field 0 8 (by decide)
  have narrow208 {a : Word} {j : Nat} (h : DisjointRead w 336 a j) : DisjointRead w 208 a j := by
    simpa using h.storeField 0 208 (by decide)
  have length8 : DisjointRead w 336 (st + 8) 8 := away.field 8 8 (by decide)
  obtain ⟨⟨pc, r1, m1⟩, enter, at_, link1, sp1, g1, arg1, count1, frame, ret, slot1, slot2,
      slot3, outer0⟩ :=
    setEnter mapped ex safe stack arg src size write site.aligned site.guard.1
      (room.trans_le (ordered.1.trans ordered.2)) (Spend.rvSlot site.record.1 site.record.2.1
          (by decide) (by decide) (by decide)) length8 fields.2.1
  dsimp only at at_ link1 sp1 g1 arg1 count1 frame ret slot1 slot2 slot3 outer0
  subst pc
  obtain ⟨⟨pc, r2, m2⟩, empty, at_, sp2, g2, length, outer, cleared⟩ :=
    dropN_run (m := m1) (r := r1) (n := k) (by rw [g1]; exact site)
      (frame.mapped safeDrop drop) (frame.mapped safeNip nip) sp1 arg1 count1 some_ old ordered.1
      (by rw [g1, frame _ _ guardAway]; exact room) (by rw [link1]; decide)
      ⟨(frame _ _ away0).trans fields.1, (frame _ _ length8).trans fields.2.1⟩
  dsimp only at at_ sp2 g2 length outer cleared
  rw [link1] at at_
  subst pc
  have own {off : Word} (fits : off.toNat + 8 ≤ 336)
      (far : ∀ i : Fin 8, 208 ≤ (off + BitVec.ofNat 64 i.val - 0).toNat) :
      readLE m2 (w + off) 8 = readLE m1 (w + off) 8 := by
    refine cleared _ _ ?_ ?_
    · simpa using DisjointRead.atOffsets w (dst := 0) (src := off) (width := 208) (count := 8) far
    have h := length8.flip.field off.toNat 8 fits
    rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at h
  have now {a : Word} {j : Nat} (one : DisjointRead w 336 a j) (two : DisjointRead (st + 8) 8 a j) :
      readLE m2 a j = readLE m a j := (cleared _ _ (narrow208 one) two).trans (frame _ _ one)
  have method : Mapped btcdRV64SetStackBase btcdRV64SetStack m2 := by
    intro i lt
    rw [← mapped i lt]
    exact single (now (j := 1) (safe.field i 1 lt) (code.2.field i 1 lt))
  have out : DisjointRead q (24 * n) (w + 192) 8 := frameAway.field 192 8 (by decide)
  have linkAway : DisjointRead (st + 8) 8 (w + 192) 8 := length8.flip.field 192 8 (by decide)
  obtain ⟨t, fill, pc, sp, thread, count, filled, placed⟩ :=
    setFill (ra := r 1) (cap := cap) (st := st) (data := data) (q := q) (n := n) method ex
      sp2 read site.aligned
      (outer.trans ret) even
      ⟨(own (off := 312) (by decide) (by decide)).trans slot1,
        (own (off := 320) (by decide) (by decide)).trans slot2,
        (own (off := 328) (by decide) (by decide)).trans slot3⟩ few space site.record
      ⟨(now away0 low).trans fields.1, length,
        (now (away.field 16 8 (by decide)) high).trans fields.2.2⟩ flag
      ((now barrier.1 barrier.2.2).trans off) source sourceAligned target site.array.2 code
      barrier.2 header ⟨out, linkAway⟩ apart.2
  refine ⟨t, enter.trans (empty.trans fill), pc, sp, thread.trans (g2.trans g1), count,
    fun a j one two three => (filled a j three two).trans (now one two), fun j lt x mem => ?_,
    (filled _ _ (frameAway.field 304 8 (by decide)) (length8.flip.field 304 8 (by decide))).trans
      ((own (off := 304) (by decide) (by decide)).trans outer0)⟩
  have ⟨fit, _, _⟩ := small_x mem
  refine (placed j lt x mem).trans ?_
  rw [cell mem]
  exact now (apart.1.field _ 8 (by omega)) (apart.2.2.field _ 8 (by omega))

end BtcLean.Impl.ISA.RV64.SavedStack
