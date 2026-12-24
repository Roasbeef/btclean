import BtcLean.Impl.ISA.RV64.SavedStackCopy
import BtcLean.Impl.ISA.RV64.ExecutePopTop

namespace BtcLean.Impl.ISA.RV64.SavedStack

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.Execute

set_option maxRecDepth 32768

variable {p : Permissions} {m0 m : Memory} {r : Nat → Word} {st data w ra main : Word} {n k c : Nat}

/-- The place after DropN's loop test: the body or the epilogue. -/
def dropTurn (c : Nat) : Word :=
  if 0 < c then btcdRV64DropNBase + 118 else btcdRV64DropNBase + 146

private theorem dropTest (few : c ≤ 1000) :
    (if decide ((word c).toInt ≤ (0#64).toInt) = true then btcdRV64DropNBase + 146#64
      else btcdRV64DropNBase + 118#64) = dropTurn c := by
  unfold dropTurn
  by_cases more : 0 < c
  · have := below more (show c < 2 ^ 31 by omega)
    rw [ite_eq_right (by rw [decide_eq_true_iff]; exact not_le.mpr this), ite_eq_left more]
    rfl
  obtain rfl : c = 0 := by omega
  rfl

/-- DropN calls nipN with index zero. -/
private theorem dropCall (mapped : Mapped btcdRV64DropNBase btcdRV64DropN m)
    (ex : TextAccess p btcdRV64DropNBase btcdRV64DropN.size)
    (safe : DisjointRead w 208 btcdRV64DropNBase btcdRV64DropN.size)
    (stack : r 2 = w + 136) (left : r 11 = word c) (arg : r 10 = st)
    (own : Span p.writable w 208) (aligned : w.toNat % 8 = 0) :
    CheckedArrives p ⟨btcdRV64DropNBase + 118, r, m⟩ fun t => t.pc = btcdRV64NipNBase ∧
      t.regs 1 = btcdRV64DropNBase + 128 ∧ t.regs 2 = w + 136 ∧ t.regs 27 = r 27 ∧
      t.regs 10 = st ∧ t.regs 11 = 0 ∧ t.mem = storeLE 4 m (w + 164) (word c) := by
  rv_window mapped ex
  simp only [stack, left, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.rvSlot own aligned (by decide) (by decide) (by decide), ?_⟩
  have image := mapped.afterStore 4 (word c) (safe.storeField 164 4 (by decide))
  rv_window image ex
  exact ⟨_, .refl, rfl, rfl, stack, rfl, arg, rfl, rfl⟩

/-- After nipN the loop counts down and tests again. -/
private theorem dropBack (mapped : Mapped btcdRV64DropNBase btcdRV64DropN m)
    (ex : TextAccess p btcdRV64DropNBase btcdRV64DropN.size)
    (stack : r 2 = w + 136) (ok : r 13 = 0) (bound : c + 1 ≤ 1000)
    (own : Span p.readable w 208) (aligned : w.toNat % 8 = 0)
    (left : (readLE m (w + 164) 4).truncate 32 = (word (c + 1)).truncate 32) (arg : readLE m (w + 200) 8 = st) :
    CheckedArrives p ⟨btcdRV64DropNBase + 128, r, m⟩ fun t => t.pc = dropTurn c ∧
      t.regs 2 = w + 136 ∧ t.regs 27 = r 27 ∧ t.regs 10 = st ∧ t.regs 11 = word c ∧
      t.mem = m := by
  rv_window mapped ex
  rw [ok, ite_eq_left (by decide)]
  change CheckedArrives p ⟨btcdRV64DropNBase + 102, _, _⟩ _
  rv_window mapped ex
  simp only [stack, BitVec.add_assoc, BitVec.reduceAdd, BitVec.ofNat_eq_ofNat] at left arg ⊢
  refine ⟨Spend.rvSlot own aligned (by decide) (by decide) (by decide),
    Spend.rvSlot own aligned (by decide) (by decide) (by decide), ?_⟩
  have less : word (c + 1) + -1#64 = word c := by
    rw [word, BitVec.ofNat_add, BitVec.add_assoc, show BitVec.ofNat 64 1 + -1#64 = 0 by decide]
    exact BitVec.add_zero _
  rw [left, arg, narrow (by omega), less, narrow (by omega)]
  rw [dropTest (by omega)]
  exact ⟨_, .refl, rfl, stack, rfl, rfl, rfl, rfl⟩

/-- DropN changes only its own frame, the frame of nipN, its argument slots and
the length of the stack. -/
def Cleared (m0 m : Memory) (w st : Word) : Prop :=
  ∀ a j, DisjointRead w 208 a j → DisjointRead (st + 8) 8 a j → readLE m a j = readLE m0 a j

/-- The parts of memory that DropN and nipN use. -/
structure Site (p : Permissions) (w st main g : Word) (c : Nat) : Prop where
  /-- DropN is executable and no store changes it. -/
  drop : TextAccess p btcdRV64DropNBase btcdRV64DropN.size
  /-- The frames miss DropN. -/
  dropSafe : DisjointRead w 208 btcdRV64DropNBase btcdRV64DropN.size ∧
    DisjointRead (st + 8) 8 btcdRV64DropNBase btcdRV64DropN.size
  /-- nipN is executable. -/
  nip : TextAccess p btcdRV64NipNBase btcdRV64NipN.size
  /-- The frames miss nipN. -/
  nipSafe : DisjointRead w 208 btcdRV64NipNBase btcdRV64NipN.size ∧
    DisjointRead (st + 8) 8 btcdRV64NipNBase btcdRV64NipN.size
  /-- The frames can be written. -/
  write : Span p.writable w 208
  /-- The frames can be read. -/
  read : Span p.readable w 208
  /-- The stack pointer is aligned. -/
  aligned : w.toNat % 8 = 0
  /-- The stack guard. -/
  guard : DataAccess p.readable (g + 16) 8 ∧ DisjointRead w 208 (g + 16) 8 ∧
    DisjointRead (st + 8) 8 (g + 16) 8
  /-- The stack object. -/
  record : Span p.readable st 24 ∧ st.toNat % 8 = 0 ∧ DataAccess p.writable (st + 8) 8
  /-- The stack object lies outside the frames. -/
  apart : DisjointRead w 208 st 24
  /-- The array of headers. -/
  array : Span p.readable main (24 * c) ∧ main.toNat % 8 = 0
  /-- The array lies outside the frames. -/
  arrayApart : DisjointRead w 208 main (24 * c)

theorem drops {g : Word} {n : Nat} (site : Site p w st main g n) (few : n ≤ 1000)
    (room : (readLE m0 (g + 16) 8).toNat < (w + 128).toNat) (field : readLE m0 st 8 = main) :
    ∀ (c : Nat) (r : Nat → Word) (m : Memory), c ≤ n →
      Mapped btcdRV64DropNBase btcdRV64DropN m → Mapped btcdRV64NipNBase btcdRV64NipN m →
      r 2 = w + 136 → r 27 = g → r 10 = st → r 11 = word c → readLE m (w + 200) 8 = st →
      readLE m (w + 136) 8 = ra → readLE m (st + 8) 8 = word c → Cleared m0 m w st →
      CheckedArrives p ⟨dropTurn c, r, m⟩ fun t => t.pc = btcdRV64DropNBase + 146 ∧
        t.regs 2 = w + 136 ∧ t.regs 27 = g ∧ readLE t.mem (w + 136) 8 = ra ∧
        Mapped btcdRV64DropNBase btcdRV64DropN t.mem ∧ readLE t.mem (st + 8) 8 = word 0 ∧
        Cleared m0 t.mem w st := by
  intro c
  induction c with
  | zero =>
    intro r m _ method _ stack thread _ _ _ link length frame
    exact ⟨_, .refl, rfl, stack, thread, link, method, length, frame⟩
  | succ c ih =>
    intro r m le method nip stack thread arg left argSlot link length frame
    obtain ⟨⟨pc, r1, m1⟩, call, at_, back, sp1, g1, arg1, zero, mem⟩ :=
      dropCall method site.drop site.dropSafe.1 stack left arg site.write site.aligned
    dsimp only at at_ back sp1 g1 arg1 zero mem
    subst pc m1
    have saved : Framed m (storeLE 4 m (w + 164) (word (c + 1))) w 208 :=
      Framed.write (by decide) fun _ _ _ => rfl
    have away : DisjointRead w 208 st 8 := by simpa using site.apart.field 0 8 (by decide)
    have length8 : DisjointRead w 208 (st + 8) 8 := site.apart.field 8 8 (by decide)
    have own : DisjointRead (st + 8) 8 st 8 := by
      simpa using DisjointRead.atOffsets st (dst := 8) (src := 0) (width := 8) (count := 8) (by decide)
    have fit : (word (24 * c)).toNat = 24 * c := by rw [word, BitVec.toNat_ofNat]; omega
    have top : DataAccess p.readable (StackPush.slot main c + 0) 8 :=
      slot site.array.1 site.array.2 (by omega) (by omega) (by simp)
    rw [plus_zero] at top
    have item : DisjointRead w 136 (StackPush.slot main c) 24 := by
      have h := (site.arrayApart.field (24 * c) 24 (by omega)).storeField 0 136 (by decide)
      rwa [show w + BitVec.ofNat 64 0 = w from BitVec.add_zero w] at h
    have method1 := saved.mapped site.dropSafe.1 method
    have guard : (readLE (storeLE 4 m (w + 164) (word (c + 1))) (r1 27 + 16) 8).toNat <
        (w + 128).toNat := by
      rw [g1, thread, saved _ _ site.guard.2.1, frame _ _ site.guard.2.1 site.guard.2.2]
      exact room
    obtain ⟨before, ⟨pc, r2, m2⟩, path, _, last, at_, sp2, g2, mem, _, _, _, ok, _⟩ :=
      nipTop (m := storeLE 4 m (w + 164) (word (c + 1))) (r := r1) (sp := w) (vm := st) (d := c)
        (main := main) (by omega) (saved.mapped site.nipSafe.1 nip) site.nip
        (by simpa using site.nipSafe.1.storeField 0 136 (by decide))
        (by simpa using site.write.field 0 136 (by decide)) site.aligned
        ⟨site.aligned, by simpa using site.read.field 0 8 (by decide)⟩ sp1
        (by rw [g1, thread]; exact site.guard.1) guard site.record.1 site.record.2.1
        site.record.2.2 (site.array.1.field (24 * c) 24 (by omega)) top.1
        (by simpa using site.apart.storeField 0 136 (by decide))
        item
        arg1 zero (by rw [back]; decide)
        ((saved _ _ away).trans ((frame _ _ away own).trans field))
        ((saved _ _ length8).trans length) ⟨rfl, rfl, rfl⟩
    dsimp only at at_ sp2 g2 mem ok
    subst pc m2
    have local_ : Framed m (storeLE 8 (storeLE 4 m (w + 164) (word (c + 1))) (w + 0) (r1 1)) w
        208 := Framed.write (by decide) saved
    have still {a : Word} {j : Nat} (one : DisjointRead w 208 a j)
        (two : DisjointRead (st + 8) 8 a j) :
        readLE (nippedAt (storeLE 4 m (w + 164) (word (c + 1))) w st (r1 1) c) a j =
          readLE m a j := (two.read_store _ _).trans (local_ _ _ one)
    have method2 : Mapped btcdRV64DropNBase btcdRV64DropN
        (nippedAt (storeLE 4 m (w + 164) (word (c + 1))) w st (r1 1) c) :=
      (local_.mapped site.dropSafe.1 method).afterStore 8 _ site.dropSafe.2
    have nip2 : Mapped btcdRV64NipNBase btcdRV64NipN
        (nippedAt (storeLE 4 m (w + 164) (word (c + 1))) w st (r1 1) c) :=
      (local_.mapped site.nipSafe.1 nip).afterStore 8 _ site.nipSafe.2
    have kept {off : Word} (fits : off.toNat + 8 ≤ 208)
        (a1 : ∀ i : Fin 8, 8 ≤ (off + BitVec.ofNat 64 i.val - 0).toNat)
        (a2 : ∀ i : Fin 8, 4 ≤ (off + BitVec.ofNat 64 i.val - 164).toNat) :
        readLE (nippedAt (storeLE 4 m (w + 164) (word (c + 1))) w st (r1 1) c) (w + off) 8 =
          readLE m (w + off) 8 := by
      have cell : DisjointRead (st + 8) 8 (w + off) 8 := by
        have h := length8.flip.field off.toNat 8 fits
        rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at h
      exact (cell.read_store _ _).trans (((DisjointRead.atOffsets w a1).read_store _ _).trans
        ((DisjointRead.atOffsets w a2).read_store _ _))
    have countdown : (readLE (nippedAt (storeLE 4 m (w + 164) (word (c + 1))) w st (r1 1) c)
        (w + 164) 4).truncate 32 = (word (c + 1)).truncate 32 := by
      have cell : DisjointRead (st + 8) 8 (w + 164) 4 := length8.flip.field 164 4 (by decide)
      have low : DisjointRead (w + 0) 8 (w + 164) 4 := DisjointRead.atOffsets w (by decide)
      unfold nippedAt
      rw [cell.read_store, low.read_store]
      exact readLE_store32 _ _ _
    rw [back] at *
    obtain ⟨⟨pc, r3, m3⟩, resume, at_, sp3, g3, arg3, left3, mem⟩ :=
      dropBack method2 site.drop (sp2.trans sp1) ok (by omega) site.read site.aligned countdown
        ((kept (off := 200) (by decide) (by decide) (by decide)).trans argSlot)
    dsimp only at at_ sp3 g3 arg3 left3 mem
    subst pc m3
    obtain ⟨t, rest, done⟩ := ih r3 _ (by omega) method2 nip2 sp3
      (g3.trans (g2.trans (g1.trans thread))) arg3 left3
      ((kept (off := 200) (by decide) (by decide) (by decide)).trans argSlot)
      ((kept (off := 136) (by decide) (by decide) (by decide)).trans link)
      (Scan.read_eight _ _ _) (fun a j one two => (still one two).trans (frame a j one two))
    rw [dropTurn, ite_eq_left (Nat.succ_pos c)]
    exact ⟨t, call.trans ((path.tail last).trans (resume.trans rest)), done⟩

/-- DropN saves its link and its receiver and enters the loop. -/
private theorem dropEnter (mapped : Mapped btcdRV64DropNBase btcdRV64DropN m)
    (ex : TextAccess p btcdRV64DropNBase btcdRV64DropN.size)
    (safe : DisjointRead w 208 btcdRV64DropNBase btcdRV64DropN.size)
    (stack : r 2 = w + 192) (arg : r 10 = st) (count : r 11 = word c) (some_ : 0 < c)
    (few : c ≤ 1000) (own : Span p.writable w 208) (aligned : w.toNat % 8 = 0)
    (guard : DataAccess p.readable (r 27 + 16) 8)
    (room : (readLE m (r 27 + 16) 8).toNat < (w + 192).toNat) :
    CheckedArrives p ⟨btcdRV64DropNBase, r, m⟩ fun t => t.pc = dropTurn c ∧
      t.regs 2 = w + 136 ∧ t.regs 27 = r 27 ∧ t.regs 10 = st ∧ t.regs 11 = word c ∧
      Framed m t.mem w 208 ∧ readLE t.mem (w + 136) 8 = r 1 ∧ readLE t.mem (w + 200) 8 = st := by
  have base : btcdRV64DropNBase = btcdRV64DropNBase + 0 := (plus_zero _).symm
  have positive := below some_ (show c < 2 ^ 31 by omega)
  rw [base]
  rv_window mapped ex
  refine ⟨guard, ?_⟩
  rw [stack, ite_eq_left (by rw [decide_eq_true_iff]; exact room)]
  rv_window mapped ex
  simp only [stack, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd, store64]
  refine ⟨Spend.rvSlot own aligned (by decide) (by decide) (by decide), ?_⟩
  have image := mapped.afterStore 8 (r 1) (safe.storeField 136 8 (by decide))
  rv_window image ex
  simp only [stack, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.rvSlot own aligned (by decide) (by decide) (by decide), ?_⟩
  rw [store64_twice]
  rv_window image ex
  rw [count, narrow (by omega), ite_eq_right (by rw [decide_eq_true_iff]; exact not_le.mpr positive)]
  rv_window image ex
  simp only [store64, arg]
  refine ⟨Spend.rvSlot own aligned (by decide) (by decide) (by decide), ?_⟩
  have second := image.afterStore 8 st (safe.storeField 200 8 (by decide))
  rv_window second ex
  rv_window second ex
  rw [count, narrow (by omega)]
  have test : (if decide ((word c).toInt ≤ (0 : Word).toInt) = true then
      btcdRV64DropNBase + 146#64 else btcdRV64DropNBase + 118#64) = dropTurn c := dropTest few
  rw [test]
  refine ⟨_, .refl, rfl, rfl, rfl, arg, count, Framed.write (by decide) (Framed.write (by decide)
    fun _ _ _ => rfl), ?_, ?_⟩
  · simp (disch := decide) only [BitVec.ofNat_eq_ofNat, DisjointRead.read_field, Scan.read_eight]
  exact Scan.read_eight _ _ _

/-- DropN empties a nonempty stack and returns to its caller. -/
theorem dropN_run {n : Nat} (site : Site p w st main (r 27) n)
    (method : Mapped btcdRV64DropNBase btcdRV64DropN m)
    (nip : Mapped btcdRV64NipNBase btcdRV64NipN m)
    (stack : r 2 = w + 192) (arg : r 10 = st) (count : r 11 = word n) (some_ : 0 < n)
    (few : n ≤ 1000) (high : (w + 128).toNat ≤ (w + 192).toNat)
    (room : (readLE m (r 27 + 16) 8).toNat < (w + 128).toNat) (even : r 1 &&& ~~~1 = r 1)
    (field : readLE m st 8 = main ∧ readLE m (st + 8) 8 = word n) :
    CheckedArrives p ⟨btcdRV64DropNBase, r, m⟩ fun t => t.pc = r 1 ∧ t.regs 2 = w + 192 ∧
      t.regs 27 = r 27 ∧ readLE t.mem (st + 8) 8 = word 0 ∧ Cleared m t.mem w st := by
  obtain ⟨⟨pc, r1, m1⟩, enter, at_, sp1, g1, arg1, left, frame, link, slot⟩ :=
    dropEnter method site.drop site.dropSafe.1 stack arg count some_ few site.write site.aligned
      site.guard.1 (room.trans_le high)
  dsimp only at at_ sp1 g1 arg1 left frame link slot
  subst pc
  obtain ⟨⟨pc, r2, m2⟩, loop, at_, sp2, g2, link2, image, length, cleared⟩ :=
    drops (m0 := m) (ra := r 1) site few room field.1 n r1 m1 le_rfl
      (frame.mapped site.dropSafe.1 method) (frame.mapped site.nipSafe.1 nip) sp1 g1 arg1 left slot
      link ((frame _ _ (site.apart.field 8 8 (by decide))).trans field.2)
      fun a j one _ => frame a j one
  dsimp only at at_ sp2 g2 link2 image length cleared
  subst pc
  have ex := site.drop
  suffices CheckedArrives p ⟨btcdRV64DropNBase + 146, r2, m2⟩ fun t => t.pc = r 1 ∧
      t.regs 2 = w + 192 ∧ t.regs 27 = r 27 ∧ readLE t.mem (st + 8) 8 = word 0 ∧
      Cleared m t.mem w st by
    obtain ⟨t, rest, done⟩ := this
    exact ⟨t, enter.trans (loop.trans rest), done⟩
  rv_window image ex
  simp only [sp2, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.rvSlot site.read site.aligned (by decide) (by decide) (by decide), ?_⟩
  rw [link2, even]
  exact ⟨rfl, rfl, g2, length, cleared⟩

end BtcLean.Impl.ISA.RV64.SavedStack
