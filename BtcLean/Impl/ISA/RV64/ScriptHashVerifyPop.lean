import BtcLean.Impl.ISA.RV64.ExecuteEqualVerify
import BtcLean.Impl.ISA.RV64.ScriptHashEqual
import BtcLean.Impl.ISA.RV64.ScriptHashHandlers
import BtcLean.Impl.ISA.RV64.ScriptHashVerifyCode
import BtcLean.Impl.ISA.RV64.ScriptHashVerifying

/-!
  # OP_EQUALVERIFY compares and pops the Boolean on RV64

  Checked claims:
  * Every run of the opcode reaches the check of the popped Boolean in
    abstractVerify.
  * The Boolean is true exactly when the two byte strings are equal.
-/

namespace BtcLean.Impl.ISA.RV64.ScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.SavedStack

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {a : StackArea} {post : State → Prop}
  {I : Word → Prop} {m : Memory} {r : Nat → Word}
  {vm main left right lcap rcap g ret op : Word} {d e : Nat}

private theorem above (y : Word) (l k i : Nat) :
    y + word k + word i - (y - word l) = word (l + k + i) := by
  rw [show word (l + k + i) = word l + word k + word i by
    rw [word, word, word, word, BitVec.ofNat_add, BitVec.ofNat_add]]
  grind

set_option maxHeartbeats 1200000 in
/-- Every run of the opcode reaches the check of the popped Boolean. -/
theorem verifyPop (makes : GoType.Makes p lib H e)
    (f : GoFrame p H a g I m m)
    (own : GoOwned p H a I vm 440 m) (align : vm.toNat % 8 = 0)
    (items : GoOwned p H a I main (24 * 1003) m) (mainAligned : main.toNat % 8 = 0)
    (apart : DisjointRead main (24 * 1003) vm 440)
    (deep : 184 ≤ a.depth ∧ 48 + e ≤ a.depth) (slots : 168 ≤ a.top)
    (code : VerifyCode p I m) (equal : Handlers p I m)
    (link : r 1 = ret) (top : r 2 = a.sp + 120) (thread : r 27 = g)
    (opcode : r 10 = op) (receiver : r 14 = vm) (bound : d + 2 ≤ 1000)
    (header : SliceAt m (vm + 288) main (word (d + 2)) 1003)
    (second : SliceAt m (StackPush.slot main (d + 1)) right 20 rcap)
    (first : SliceAt m (StackPush.slot main d) left 20 lcap)
    (lefts : Span I left 20 ∧ Span p.readable left 20)
    (rights : Span I right 20 ∧ Span p.readable right 20) (distinct : right ≠ left)
    (room : H.charge 1 ≤ H.room m)
    (next : ∀ r' heap bit,
      bit = decide (∀ j : Nat, j < 20 → m (right + word j) = m (left + word j)) →
      r' 2 = a.sp → r' 27 = g → r' 10 = (if bit then 1 else 0) → r' 11 = 0 →
      Verifying p H a g ret op I vm main d (H.charge 1) m heap →
      Served p lib post ⟨btcdRV64AbstractVerifyBase + 54, r', heap⟩) :
    Served p lib post ⟨btcdRV64OpcodeEqualVerifyBase, r, m⟩ := by
  have low := f.held.deep
  have area : Span p.writable a.sp 168 := by
    have := f.held.high (off := 0) (n := 168) f.held.write (by omega)
    rwa [show a.sp + word 0 = a.sp from BitVec.add_zero _] at this
  have place (k : Nat) (hk : k ≤ 168) : (a.sp + word k).toNat = a.sp.toNat + k ∨ k = 168 := by
    have := area.1
    rw [word, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have at72 : (a.sp + 72).toNat = a.sp.toNat + 72 :=
    (place 72 (by decide)).resolve_right (by decide)
  have at120 : (a.sp + 120).toNat = a.sp.toNat + 120 :=
    (place 120 (by decide)).resolve_right (by decide)
  have lt : d < 1003 := by omega
  have inner : 24 * d + 24 ≤ 24 * 1003 := by omega
  -- The wrapper saves its arguments and calls opcodeEqual.
  refine Served.block (enterEqualVerify (sp := a.sp + 72) code.outer.2.2 code.outer.1
    (f.apart (off := 72) (k := 96) code.outer.2.1 slots)
    (area.field 72 96 (by decide)) (by have := f.aligned; omega)
    (top.trans (BitVec.add_assoc a.sp 72 48).symm)
    (by rw [thread]; exact ⟨f.guard.1, f.guard.2.1⟩)
    (by
      have := f.bound
      rw [thread, BitVec.add_assoc]
      change _ < (a.sp + 120).toNat
      omega)) ?_
  rintro ⟨pc, r1, m1⟩ ⟨at1, link1, sp1, g1, vm1, mem1⟩
  dsimp only at at1 link1 sp1 g1 vm1 mem1
  rw [link, opcode, receiver] at mem1
  subst pc
  have frame1 : Framed m m1 (a.sp + 72) 96 := by
    rw [mem1]
    exact Framed.write (by decide) (Framed.write (by decide)
      (Framed.write (by decide) (Framed.write (by decide) fun _ _ _ => rfl)))
  have words1 : readLE m1 (a.sp + word 72) 8 = ret ∧ readLE m1 (a.sp + word 128) 8 = op ∧
      readLE m1 (a.sp + word 160) 8 = vm ∧
      readLE m1 (a.sp + word 120) 8 = readLE m (a.sp + word 120) 8 := by
    rw [mem1]
    simp (disch := decide) only [verifySpills, word, BitVec.add_assoc, BitVec.reduceAdd,
      BitVec.ofNat_eq_ofNat, DisjointRead.read_field, Scan.read_eight, and_self]
  have left1 : Left p H a g I vm main d 0 m m1 :=
    (Left.refl f).step f own items deep.1 slots lt (fun x far _ _ => byte_of_read
      (frame1 _ _ (at_byte (off_part (k := 72) (n := 96) (by decide) far)))) words1.2.2.2
  have frame1' := left1.frame.rebase
  have own1 := own.after left1.grown
  have items1 := items.after left1.grown
  have code1 := code.after left1.frame fun _ => id
  have equal1 := equal.after left1.frame fun _ => id
  have keepEngine (o : Nat) (ho : o + 8 ≤ 440) :
      readLE m1 (vm + word o) 8 = readLE m (vm + word o) 8 :=
    frame1 _ _ (f.held.apart (off := 72) (n := 96) (own.off.field o 8 ho) (by omega))
  have keepSlot (i : Nat) (hi : i < 1003) (o : Nat) (ho : o + 8 ≤ 24) :
      readLE m1 (StackPush.slot main i + word o) 8 = readLE m (StackPush.slot main i + word o) 8 :=
    frame1 _ _ (f.held.apart (off := 72) (n := 96)
      ((items.off.field (24 * i) 24 (by omega)).field o 8 ho) (by omega))
  have slice1 {i : Nat} {x y z : Word} (hi : i < 1003)
      (h : SliceAt m (StackPush.slot main i) x y z) : SliceAt m1 (StackPush.slot main i) x y z :=
    ⟨by simpa [word] using (keepSlot i hi 0 (by decide)).trans (by simpa [word] using h.1),
      (keepSlot i hi 8 (by decide)).trans h.2.1, (keepSlot i hi 16 (by decide)).trans h.2.2⟩
  have header1 : SliceAt m1 (vm + 288) main (word (d + 2)) 1003 := by
    obtain ⟨h0, h1, h2⟩ := header
    simp only [SliceAt, BitVec.add_assoc] at h0 h1 h2 ⊢
    exact ⟨(keepEngine 288 (by decide)).trans h0, (keepEngine 296 (by decide)).trans h1,
      (keepEngine 304 (by decide)).trans h2⟩
  have answer : decide (∀ j : Nat, j < 20 → m1 (right + word j) = m1 (left + word j)) =
      decide (∀ j : Nat, j < 20 → m (right + word j) = m (left + word j)) :=
    decide_eq_decide.mpr (forall_congr' fun j => forall_congr' fun hj => by
      rw [left1.frame.same _ (rights.1.2 j hj), left1.frame.same _ (lefts.1.2 j hj)])
  have sum : a.sp - word 48 + 120 = a.sp + 72 := by
    rw [word]
    bv_omega
  have sum' : a.sp - word 48 + word 120 = a.sp + word 72 := sum
  -- opcodeEqual.
  refine equalRun makes (a := a.callee 48 (a.depth - 48) 168)
    (ret := btcdRV64OpcodeEqualVerifyBase + 54)
    (frame1'.callee (by omega) (by omega) (by decide))
    (own1.callee frame1' (by omega) (by omega)) align
    (items1.callee frame1' (by omega) (by omega)) mainAligned apart
    ⟨show 136 ≤ a.depth - 48 by omega, show e ≤ a.depth - 48 by omega⟩ (show 168 ≤ 168 from le_rfl)
    equal1.equal equal1.nip equal1.compareJump equal1.compare equal1.newJump equal1.new equal1.byte
    equal1.barrier link1 (by decide) (sp1.trans sum.symm) (g1.trans thread) (vm1.trans receiver)
    bound header1 (slice1 (by omega) second) (slice1 lt first) lefts rights distinct
    (by have := left1.grown.room; omega) fun t ptr tpc top2 g2 nil done => ?_
  rw [answer] at done
  generalize decide (∀ j : Nat, j < 20 → m (right + word j) = m (left + word j)) = bit at done next
  obtain ⟨pc, r2, m2⟩ := t
  dsimp only at tpc top2 g2 nil done
  subst pc
  have down : a.sp - word 48 - word 136 = a.sp - word 184 := by
    rw [BitVec.sub_sub]
    rfl
  have rest2 (x : Word) (safe : H.Safe a.sp m1 x) (far : 352 ≤ (x - (a.sp - word 184)).toNat)
      (miss : 8 ≤ (x - (vm + 296)).toNat) (gap : 24 ≤ (x - StackPush.slot main d).toNat) :
      m2 x = m1 x :=
    done.rest x (f.held.safe safe (by omega))
      (by change 304 ≤ (x - (a.sp - word 48 - word 136)).toNat; rw [down]; omega) miss gap
  -- Words of the frames above opcodeEqual.
  have engineGap (k : Nat) (hk : k + 8 ≤ 168) : DisjointRead (vm + 296) 8 (a.sp + word k) 8 :=
    (own.frame f (off := k) (l := 8) (by omega)).flip.storeField 296 8 (by decide)
  have slotGap (k : Nat) (hk : k + 8 ≤ 168) :
      DisjointRead (StackPush.slot main d) 24 (a.sp + word k) 8 :=
    (items.frame f (off := k) (l := 8) (by omega)).flip.storeField (24 * d) 24 inner
  have done72 : readLE m2 (a.sp + word 72) 8 = readLE m1 (a.sp + word 72) 8 := by
    have := done.link
    rwa [show (a.callee 48 (a.depth - 48) 168).sp + word 120 = a.sp + word 72 from sum'] at this
  have done120 (k : Nat) (lo : 120 ≤ k) (hk : k + 8 ≤ 168) :
      readLE m2 (a.sp + word k) 8 = readLE m1 (a.sp + word k) 8 := by
    refine Taproot.read_kept (P := fun x => ∃ i, i < 8 ∧ x = a.sp + word k + word i) ?_
      ⟨(area.field k 8 hk).1, fun i hi => ⟨i, hi, rfl⟩⟩
    rintro x ⟨i, hi, rfl⟩
    refine done.rest _ (f.held.safe ((left1.frame.slot (off := k) (k := 8) (by omega)).2 i hi)
      (by omega)) ?_ (engineGap k hk i hi) (slotGap k hk i hi)
    change 304 ≤ (a.sp + word k + word i - (a.sp - word 48 - word 136)).toNat
    rw [down, above, word, BitVec.toNat_ofNat]
    omega
  have left2 : Left p H a g I vm main d (0 + H.charge 1) m m2 :=
    left1.call f own items deep.1 slots lt done.grown rest2 (done120 120 (by decide) (by decide))
  rw [Nat.zero_add] at left2
  -- The wrapper calls abstractVerify.
  refine Served.block (callVerify (sp := a.sp + 72) (op := op) (vm := vm)
    (left2.frame.mapped code.outer.2.1 code.outer.2.2) code.outer.1 (top2.trans sum) nil.1
    (by
      rw [BitVec.add_assoc]
      exact (done120 128 (by decide) (by decide)).trans words1.2.1)
    (by
      rw [BitVec.add_assoc]
      exact (done120 160 (by decide) (by decide)).trans words1.2.2.1)
    (by rw [BitVec.add_assoc]; exact f.load (off := 128) (by omega) (by decide))
    (by rw [BitVec.add_assoc]; exact f.load (off := 160) (by omega) (by decide))) ?_
  rintro ⟨pc, r3, m3⟩ ⟨at3, link3, sp3, g3, a3, b3, c3, mem3⟩
  dsimp only at at3 link3 sp3 g3 a3 b3 c3 mem3
  subst pc m3
  have thread3 : r3 27 = g := g3.trans g2
  have bound2 : (readLE m2 (g + 16) 8).toNat + a.depth ≤ a.sp.toNat := by
    rw [left2.frame.read f.guard.2.2]
    exact f.bound
  refine Served.block (enterVerify (sp := a.sp)
    (left2.frame.mapped code.helper.2.1 code.helper.2.2) code.helper.1
    (f.text code.helper.2.1 (by omega)) (by simpa using area.field 0 104 (by decide)) f.aligned sp3
    (by rw [thread3]; exact ⟨f.guard.1, f.guard.2.1⟩) (by rw [thread3, at72]; omega)
    (by rw [b3]; exact ⟨Nat.mod_one _, by simpa using own.read.field 0 1 (by decide)⟩)) ?_
  rintro ⟨pc, r4, m4⟩ ⟨at4, link4, sp4, g4, a4, mem4⟩
  dsimp only at at4 link4 sp4 g4 a4 mem4
  rw [link3, a3, c3] at mem4
  subst pc
  have frame4 : Framed m2 m4 a.sp 104 := by
    rw [mem4]
    exact Framed.write (by decide) (Framed.write (by decide)
      (Framed.write (by decide) fun _ _ _ => rfl))
  have words4 : readLE m4 (a.sp + word 0) 8 = btcdRV64OpcodeEqualVerifyBase + 68 ∧
      readLE m4 (a.sp + word 80) 8 = op ∧ readLE m4 (a.sp + word 96) 8 = 21 ∧
      readLE m4 (a.sp + word 72) 8 = readLE m2 (a.sp + word 72) 8 ∧
      readLE m4 (a.sp + word 120) 8 = readLE m2 (a.sp + word 120) 8 := by
    rw [mem4]
    simp (disch := decide) only [abstractFrame, word, BitVec.ofNat_eq_ofNat,
      DisjointRead.read_field, Scan.read_eight, and_self]
  have away0 {x : Word} (far : 352 ≤ (x - (a.sp - word 184)).toNat) : 104 ≤ (x - a.sp).toNat := by
    simpa [word] using off_part (k := 0) (n := 104) (by decide) far
  have left4 : Left p H a g I vm main d (H.charge 1) m m4 :=
    left2.step f own items deep.1 slots lt (fun x far _ _ => byte_of_read
      (frame4 _ _ (at_byte (away0 far)))) words4.2.2.2.2
  -- PopBool.
  have base : (a.sp - word 160).toNat = a.sp.toNat - 160 := StackArea.below_nat (by omega)
  have up : a.sp - word 160 + 160 = a.sp := BitVec.sub_add_cancel _ _
  have popWrite : Span p.writable (a.sp - word 160) 160 :=
    f.held.low (k := 160) (n := 160) f.held.write (by omega) (by omega)
  have popRead : Span p.readable (a.sp - word 160) 160 :=
    f.held.low (k := 160) (n := 160) f.held.read (by omega) (by omega)
  have below {b : Word} {k : Nat} (span : Span a.Off b k) :
      DisjointRead (a.sp - word 160) 160 b k :=
    belowFrame f.held span (by omega) (by omega)
  have text {b : Word} {k : Nat} (span : Span I b k) : DisjointRead (a.sp - word 160) 160 b k :=
    below (span.mono f.off)
  have low104 {b : Word} {k : Nat} (span : Span a.Off b k) : DisjointRead a.sp 104 b k :=
    fun i hi => f.held.off_base (span.2 i hi) (by omega)
  have aligned288 : (vm + 288).toNat % 8 = 0 := by
    rw [BitVec.toNat_add]
    change (vm.toNat + 288) % 2 ^ 64 % 8 = 0
    have := own.read.1
    omega
  have slotAligned : (StackPush.slot main d).toNat % 8 = 0 := by
    rw [StackPush.slot, word, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have header4 : SliceAt m4 (vm + 288) main (word (d + 1)) 1003 := by
    have keep (o : Nat) (ho : o + 8 ≤ 440) :
        readLE m4 (vm + word o) 8 = readLE m2 (vm + word o) 8 :=
      frame4 _ _ (low104 (own.off.field o 8 ho))
    obtain ⟨h0, h1, h2⟩ := done.header
    simp only [SliceAt, BitVec.add_assoc] at h0 h1 h2 ⊢
    exact ⟨(keep 288 (by decide)).trans h0, (keep 296 (by decide)).trans h1,
      (keep 304 (by decide)).trans h2⟩
  have item4 : SliceAt m4 (StackPush.slot main d) ptr (word bit.toNat) (word bit.toNat) := by
    have keep (o : Nat) (ho : o + 8 ≤ 24) : readLE m4 (StackPush.slot main d + word o) 8 =
        readLE m2 (StackPush.slot main d + word o) 8 :=
      frame4 _ _ (low104 ((items.off.field (24 * d) 24 inner).field o 8 ho))
    exact ⟨by simpa [word] using (keep 0 (by decide)).trans (by simpa [word] using done.item.1),
      (keep 8 (by decide)).trans done.item.2.1, (keep 16 (by decide)).trans done.item.2.2⟩
  obtain ⟨bytes, size, value, reads, offs, miss, view⟩ : ∃ bytes : List UInt8,
      bytes.length = bit.toNat ∧ Script.castToBool bytes = bit ∧
      Span p.readable ptr bytes.length ∧ Span a.Off ptr bytes.length ∧
      DisjointRead (vm + 288 + 8) 8 ptr bytes.length ∧
      ∀ j (hj : j < bytes.length), m4 (ptr + word j) = bytes[j].toBitVec := by
    cases bit with
    | false =>
      exact ⟨[], rfl, rfl, ⟨ptr.isLt.le, nofun⟩, ⟨ptr.isLt.le, nofun⟩, nofun, nofun⟩
    | true =>
      obtain ⟨object, fresh, one⟩ := done.object rfl
      have zero : ptr + word 0 = ptr := BitVec.add_zero _
      have free : ∀ i, i < 1 → ¬H.live m1 (ptr + word i) := fun i hi => by
        obtain rfl : i = 0 := by omega
        rwa [zero]
      have far : Span a.Off ptr 1 := ⟨object.read.1, fun i hi =>
        left1.frame.used.free_off f.held (free i hi)⟩
      refine ⟨[1], rfl, by decide, object.read, far, ?_, fun j hj => ?_⟩
      · rw [BitVec.add_assoc]
        exact (own1.miss free).flip.storeField 296 8 (by decide)
      · obtain rfl : j = 0 := by simpa using hj
        rw [zero]
        refine (byte_of_read (frame4 _ _ ?_)).trans one
        exact low104 far
  rw [← size] at item4
  have data4 : readLE m4 (vm + 288) 8 = main := by
    have := header4.1
    rwa [show vm + 288 + 0 = vm + 288 from BitVec.add_zero _] at this
  have update : DataAccess p.writable (vm + 288 + 8) 8 :=
    Spend.rvSlot (off := 8) (own.write.field 288 24 (by decide)) aligned288 (by decide)
      (by decide) (by decide)
  have thread4 : r4 27 = g := g4.trans thread3
  refine Served.block (OpCheckSig.returns_arrive (popFromStack (r := r4) (m := m4)
    (sp := a.sp - word 160) (vm := vm + 288) (main := main) (d := d) (bytes := bytes) (by omega)
    (left4.frame.mapped code.pop.2.1 code.pop.2.2) code.pop.1 (text code.pop.2.1)
    (left4.frame.mapped code.nip.2.1 code.nip.2.2) code.nip.1 (text code.nip.2.1) popWrite popRead
    (by have := f.aligned; omega) (sp4.trans up.symm) (by have := a.sp.isLt; omega)
    (by rw [thread4]; exact ⟨f.guard.1, f.guard.2.1⟩) (by rw [thread4]; exact text f.guard.2.2)
    (by
      rw [thread4, left4.frame.read f.guard.2.2, BitVec.toNat_add, base]
      change _ < (a.sp.toNat - 160 + 128) % 2 ^ 64
      have := f.bound
      have := a.sp.isLt
      omega)
    (own.read.field 288 24 (by decide)) aligned288 update (items.read.field (24 * d) 24 inner)
    slotAligned (below (own.off.field 288 24 (by decide)))
    (below (items.off.field (24 * d) 24 inner)) (a4.trans (congrArg (· + 288) b3)) data4
    header4.2.1 item4 reads (by rw [size]; cases bit <;> decide) (below offs) miss view
    (by rw [link4]; decide))) ?_
  rintro ⟨pc, r5, m5⟩ ⟨at5, sp5, g5, mem5, a5, b5, -⟩
  dsimp only at at5 sp5 g5 mem5 a5 b5
  rw [link4] at at5 mem5
  subst pc
  have read5 {b : Word} {k : Nat} (one : DisjointRead (a.sp - word 160) 160 b k)
      (two : DisjointRead (vm + 296) 8 b k) : readLE m5 b k = readLE m4 b k := by
    rw [mem5]
    exact poppedAt_read d one (by rwa [BitVec.add_assoc]) _ _
  have words5 (k : Nat) (hk : k + 8 ≤ 168) :
      readLE m5 (a.sp + word k) 8 = readLE m4 (a.sp + word k) 8 := by
    refine read5 (fun i hi => ?_) (engineGap k hk)
    rw [← word, above, word, BitVec.toNat_ofNat]
    omega
  have left5 : Left p H a g I vm main d (H.charge 1) m m5 := by
    refine left4.step f own items deep.1 slots lt (fun x far miss _ => byte_of_read
      (read5 (at_byte ?_) (at_byte miss))) (words5 120 (by decide))
    have := (at_byte far).storeField 24 160 (by decide) 0 Nat.one_pos
    rw [show a.sp - word 184 + BitVec.ofNat 64 24 = a.sp - word 160 by
      rw [word, word]; bv_omega] at this
    simpa using this
  have engine5 (o : Nat) (ho : o + 8 ≤ 440) (gap : o + 8 ≤ 296 ∨ 304 ≤ o) :
      readLE m5 (vm + word o) 8 = readLE m4 (vm + word o) 8 := by
    refine read5 (below (own.off.field o 8 ho)) fun i hi => ?_
    simp only [word, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.reduceToNat]
    omega
  refine next r5 m5 bit rfl (sp5.trans sp4) (g5.trans thread4) (by rw [a5, value]) b5 {
    left := left5
    header := ?_
    back := (words5 72 (by decide)).trans (words4.2.2.2.1.trans (done72.trans words1.1))
    inner := (words5 0 (by decide)).trans words4.1
    record := (words5 80 (by decide)).trans words4.2.1
    code := (words5 96 (by decide)).trans words4.2.2.1 }
  refine ⟨?_, by rw [mem5]; exact Scan.read_eight _ _ _, ?_⟩
  · rw [show vm + 288 + 0 = vm + 288 from BitVec.add_zero _]
    exact (engine5 288 (by decide) (by decide)).trans data4
  · have h2 := header4.2.2
    rw [BitVec.add_assoc] at h2 ⊢
    exact (engine5 304 (by decide) (by decide)).trans h2

end BtcLean.Impl.ISA.RV64.ScriptHash
