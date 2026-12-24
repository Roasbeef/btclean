import BtcLean.Impl.ISA.ProtectedInput
import BtcLean.Impl.ISA.RV64.ParseComplete
import BtcLean.Impl.ISA.RV64.ScriptHashCondition
import BtcLean.Impl.ISA.RV64.ScriptHashParsed
import BtcLean.Impl.ISA.RV64.ScriptHashRedeem
import BtcLean.Impl.ISA.RV64.ScriptHashRestoreRun

/-!
  # Step accepts the locking script of a P2SH spend on RV64

  At the end of the locking script, Step pops its result and checks that the
  redeem script parses. This joins the two blocks of Step with the calls to
  CheckErrorCondition and checkScriptParses.

  Checked claims:
  * If the result is true and the redeem script parses, Step gets to the
    extension of the script list with a nil error.
  * The redeem script's slice is then in Step's frame.
-/

namespace BtcLean.Impl.ISA.RV64.ScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Tokenizer (word LiveTables)
open BtcLean.Impl.ISA.RV64.SavedStack

set_option maxRecDepth 32768

variable {p : Permissions} {H : GoHeap} {a : StackArea} {I J : Word → Prop} {m heap : Memory}
  {r : Nat → Word} {vm main q data cap g buf icap : Word} {n d : Nat} {item bytes : List UInt8}

/-- The opcode tables among the inputs. -/
structure Tables (p : Permissions) (I : Word → Prop) (data : Word) (bytes : List UInt8)
    (m : Memory) : Prop where
  /-- The pointer to the table. -/
  slot : Span I btcdRV64Slot 8
  /-- The records. -/
  records : Span I btcdRV64OpcodesBase (256 * 32)
  /-- The flags of the success opcodes. -/
  hits : Span I btcdRV64SuccessBase 256
  /-- The tables hold the opcodes. -/
  live : LiveTables m btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase
  /-- Each script byte selects a readable record. -/
  lookup : ∀ i (hi : i < bytes.length), Next.LookupAccess p data bytes.length bytes[i]

/-- The tables stay when the inputs do. -/
theorem Tables.after (t : Tables p I data bytes m) (same : ∀ x, I x → heap x = m x) :
    Tables p I data bytes heap := by
  have input : Tokenizer.ProtectedInput I btcdRV64OpcodesBase btcdRV64OpcodesBase btcdRV64Slot
      btcdRV64OpcodesBase btcdRV64SuccessBase 0 :=
    ⟨front t.records (by decide), front t.records (by decide), t.slot, t.records, t.hits⟩
  exact { t with live := input.tables same t.live }

/-- More inputs. -/
theorem Tables.mono (t : Tables p I data bytes m) (wide : ∀ x, I x → J x) :
    Tables p J data bytes m :=
  { t with
    slot := t.slot.mono wide
    records := t.records.mono wide
    hits := t.hits.mono wide }

/-- The parser can work below Step's frame. -/
theorem parseAccess (f : GoFrame p H a g I m m) (deep : 328 ≤ a.depth) (slots : 296 ≤ a.top)
    (parser : Linked p I m (btcdRV64CheckScriptParsesBase, btcdRV64CheckScriptParses))
    (next : Linked p I m (btcdRV64NextBase, btcdRV64Next))
    (tables : Tables p I data bytes m) (barrier : Span I btcdRV64Barrier 4)
    (flag : DataAccess p.readable btcdRV64Barrier 4) (script : Span I data bytes.length) :
    Parse.Readable p (a.sp - word 224) g data bytes := by
  have low := f.held.deep
  have base (k : Nat) (le : k ≤ a.depth) : (a.sp - word k).toNat = a.sp.toNat - k :=
    StackArea.below_nat (by omega)
  have spill : Next.frame (a.sp - word 224) = a.sp - word 328 := by
    rw [Next.frame, word, word]
    bv_omega
  have big {b : Word} {k : Nat} (span : Span I b k) : DisjointRead (a.sp - word 224) 248 b k :=
    belowFrame f.held (span.mono f.off) (by omega) (by omega)
  have tiny {b : Word} {k : Nat} (span : Span I b k) : DisjointRead (a.sp - word 328) 8 b k :=
    belowFrame f.held (span.mono f.off) (by omega) (by omega)
  have aligned := f.aligned
  have write := f.held.low (k := 224) (n := 248) f.held.write (by omega) (by omega)
  have read := f.held.low (k := 224) (n := 248) f.held.read (by omega) (by omega)
  have link : (Next.frame (a.sp - word 224)).toNat % 8 = 0 := by
    rw [spill, base 328 (by omega)]
    omega
  refine ⟨⟨parser.1, big parser.2.1, read, write, by rw [base 224 (by omega)]; omega, next.1, ?_,
      ⟨link, ?_⟩, ⟨link, ?_⟩⟩, ⟨f.guard.1, f.guard.2.1⟩, big f.guard.2.2, ?_,
    ⟨big script, big tables.slot, big tables.records, big tables.hits⟩, ?_,
    (big next.2.1).storeField 112 88 (by decide), flag, big barrier, ?_, tables.lookup⟩ <;>
    rw [spill]
  · exact tiny next.2.1
  · exact f.held.low (k := 328) (n := 8) f.held.write deep (by omega)
  · exact f.held.low (k := 328) (n := 8) f.held.read deep (by omega)
  · exact tiny f.guard.2.2
  · exact ⟨tiny script, tiny tables.slot, tiny tables.records, tiny tables.hits⟩
  · exact tiny barrier

private theorem popped_count {w link : Word} :
    readLE (popped m w vm link d) (vm + 296) 8 = word d := by
  rw [popped, Execute.poppedAt, Execute.nippedAt, BitVec.add_assoc vm,
    show (288 : Word) + 8 = 296 from rfl]
  exact Scan.read_eight ..

/-- A P2SH spend with a true locking script and a redeem script that parses
gets to the extension of the script list. -/
theorem redeemRun (f : GoFrame p H a g I m m) (own : GoOwned p H a I vm 440 m)
    (align : vm.toNat % 8 = 0) (items : GoOwned p H a I main (24 * 1003) m)
    (mainAligned : main.toNat % 8 = 0) (apart : DisjointRead main (24 * 1003) vm 440)
    (deep : 328 ≤ a.depth) (slots : 296 ≤ a.top)
    (step : Linked p I m (btcdRV64EngineStepBase, btcdRV64EngineStep))
    (check : Linked p I m (btcdRV64CheckErrorConditionBase, btcdRV64CheckErrorCondition))
    (pop : Linked p I m (btcdRV64PopBoolBase, btcdRV64PopBool))
    (nip : Linked p I m (btcdRV64NipNBase, btcdRV64NipN))
    (parser : Linked p I m (btcdRV64CheckScriptParsesBase, btcdRV64CheckScriptParses))
    (next : Linked p I m (btcdRV64NextBase, btcdRV64Next))
    (tables : Tables p I data bytes m)
    (barrier : Span I btcdRV64Barrier 4 ∧ DataAccess p.readable btcdRV64Barrier 4 ∧
      readLE m btcdRV64Barrier 4 = 0)
    (top : r 2 = a.sp) (thread : r 27 = g) (saved : readLE m (a.sp + 264) 8 = vm)
    (index : readLE m (vm + 152) 8 = 1 ∧ readLE m (vm + 136) 8 = 2)
    (marked : readLE m (vm + 82) 1 = 1) (version : readLE m (vm + 80) 2 = 0)
    (untapped : readLE m (vm + 424) 8 = 0) (bound : d + 1 ≤ 1000)
    (stack : SliceAt m (vm + 288) main (word (d + 1)) 1003)
    (last : SliceAt m (StackPush.slot main d) buf (word item.length) icap)
    (result : Span I buf item.length ∧ Span p.readable buf item.length)
    (view : ∀ j (hj : j < item.length), m (buf + word j) = item[j].toBitVec)
    (yes : Script.castToBool item = true) (limit : item.length < 2 ^ 63)
    (slice : readLE m (vm + 264) 8 = q ∧ readLE m (vm + 272) 8 = word (n + 1)) (few : n ≤ 1000)
    (source : Span I q (24 * (n + 1)) ∧ Span p.readable q (24 * (n + 1)) ∧ q.toNat % 8 = 0)
    (header : SliceAt m (q + word (24 * n)) data (word bytes.length) cap)
    (script : Span I data bytes.length)
    (contents : ∀ i (hi : i < bytes.length), m (data + word i) = bytes[i].toBitVec)
    (size : bytes.length < 2 ^ 31) (fits : bytes.length ≤ cap.toNat) (small : cap.toNat < 2 ^ 63)
    (valid : Spend.Parses bytes) :
    CheckedArrives p ⟨btcdRV64EngineStepBase + 292, r, m⟩
      (Parsed p H a g I vm data (word bytes.length) cap d m) := by
  have low := f.held.deep
  have base (k : Nat) (le : k ≤ a.depth) : (a.sp - word k).toNat = a.sp.toNat - k :=
    StackArea.below_nat (by omega)
  have down (k : Nat) : a.sp - word k + word k = a.sp := BitVec.sub_add_cancel _ _
  have aligned := f.aligned
  have read : Span p.readable a.sp 296 := front (f.held.base f.held.read) slots
  have write : Span p.writable a.sp 296 := front (f.held.base f.held.write) slots
  have code {b : Word} {k : Nat} (span : Span I b k) : DisjointRead vm 440 b k :=
    fun i hi => own.apart _ (span.2 i hi)
  have off {b : Word} {k : Nat} (span : Span I b k) : Span a.Off b k := span.mono f.off
  have under {b : Word} {k : Nat} (span : Span a.Off b k) :
      DisjointRead (a.sp - word 208) 208 b k := belowFrame f.held span (by omega) (by omega)
  refine follow (checkCall step.2.2 step.1 (code step.2.1) read aligned own.read own.write align
    top saved index.1 marked) ?_
  rintro ⟨pc, r1, m1⟩ ⟨at1, link1, sp1, g1, a10, a11, mem1⟩
  dsimp only at at1 link1 sp1 g1 a10 a11 mem1
  subst pc
  have writes1 : Framed m m1 vm 440 := by
    rw [mem1]
    exact Framed.write (by decide) (Framed.write (by decide) (Framed.write (by decide)
      fun _ _ _ => rfl))
  obtain ⟨f1, own1⟩ := f.wrote own writes1
  have keep1 {b : Word} {k : Nat} (gap : DisjointRead vm 440 b k) : readLE m1 b k = readLE m b k :=
    writes1 _ _ gap
  have low208 := f.held.low (k := 208) (n := 208) f.held.write (by omega) (by omega)
  have view208 := f.held.low (k := 208) (n := 208) f.held.read (by omega) (by omega)
  have align1 : (a.sp - word 208).toNat % 8 = 0 := by rw [base 208 (by omega)]; omega
  have rowFits : 24 * d + 24 ≤ 24 * 1003 := by omega
  have row := items.read.field (24 * d) 24 rowFits
  have rowOff := items.off.field (24 * d) 24 rowFits
  have rowGap : DisjointRead vm 440 (StackPush.slot main d) 24 :=
    apart.flip.field (24 * d) 24 rowFits
  have rowAligned : (StackPush.slot main d).toNat % 8 = 0 := by
    rw [StackPush.slot, word, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have engine1 : SliceAt m1 (vm + 288) main (word (d + 1)) 1003 ∧ readLE m1 (vm + 152) 8 = 2 ∧
      readLE m1 (vm + 136) 8 = 2 ∧ readLE m1 (vm + 424) 8 = 0 ∧
      readLE m1 (vm + 160) 8 = 0 ∧ readLE m1 (vm + 376) 8 = 0 := by
    rw [mem1]
    simp only [SliceAt, BitVec.add_assoc] at stack ⊢
    simp (disch := decide) only [checking, Execute.resetCounters, DisjointRead.read_field,
      Scan.read_eight]
    exact ⟨stack, trivial, index.2, untapped, trivial, trivial⟩
  have last1 : SliceAt m1 (StackPush.slot main d) buf (word item.length) icap := by
    have h := rowGap
    refine ⟨(keep1 (h.field 0 8 (by decide))).trans last.1,
      (keep1 (h.field 8 8 (by decide))).trans last.2.1,
      (keep1 (h.field 16 8 (by decide))).trans last.2.2⟩
  have guard1 : (readLE m1 (r1 27 + 16) 8).toNat < (a.sp - word 208 + 128).toNat := by
    rw [g1, thread, f1.read f.guard.2.2, BitVec.toNat_add, base 208 (by omega)]
    have := f.bound
    have := a.sp.isLt
    change _ < (a.sp.toNat - 208 + 128) % 2 ^ 64
    omega
  refine follow (conditionPop (w := a.sp - word 208) (d := d) (main := main) (buf := buf)
    (cap := icap) (item := item) (check.now f1) check.1 (under (off check.2.1)) (pop.now f1) pop.1
    (under (off pop.2.1)) (nip.now f1) nip.1 (under (off nip.2.1)) low208 view208 align1
    (sp1.trans (down 208).symm) ?_ ?_ ?_ guard1 own.read own.write align (under own.off) a10 a11
    ⟨engine1.2.1, engine1.2.2.1⟩ engine1.2.2.2.1 bound engine1.1 row rowAligned (under rowOff) last1
    result.2 limit (under (off result.1)) (code result.1)
    fun j hj => (f1.same _ (result.1.2 j hj)).trans (view j hj)) ?_
  · rw [base 208 (by omega)]
    have := a.sp.isLt
    omega
  · rw [g1, thread]
    exact ⟨f.guard.1, f.guard.2.1⟩
  · rw [g1, thread]
    exact under (off f.guard.2.2)
  rintro ⟨pc, r2, m2⟩ ⟨at2, sp2, g2, b10, b11, mem2⟩
  dsimp only at at2 sp2 g2 b10 b11 mem2
  subst pc
  rw [yes] at b10
  have keep2 {b : Word} {k : Nat} (frame : DisjointRead (a.sp - word 208) 208 b k)
      (length : DisjointRead (vm + 296) 8 b k) : readLE m2 b k = readLE m1 b k := by
    rw [mem2]
    exact popped_read frame length ..
  have saved2 : readLE m2 (a.sp - word 208 + 160) 8 = btcdRV64EngineStepBase + 422 := by
    rw [mem2, popped_link (under own.off), link1]
  have count2 : readLE m2 (vm + 296) 8 = word d := by rw [mem2, popped_count]
  have outer2 (x : Word) (away : a.Off x) (far : 440 ≤ (x - vm).toNat) : m2 x = m1 x := by
    have at_ {b : Word} {size : Nat} (h : size ≤ (x - b).toNat) : DisjointRead b size x 1 := by
      intro i hi
      obtain rfl : i = 0 := by omega
      simpa using h
    have same := keep2 (at_ (f.held.off_low away (k := 208) (by omega) (by omega)))
      ((at_ far).storeField 296 8 (by decide))
    rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte] at same
    simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) same
  obtain ⟨f2, grown2⟩ := f1.quiet
    (fun x mine => outer2 x (f.held.records x mine) (own.records mine))
    fun x mem => outer2 x (f.off x mem) (own.apart x mem)
  refine follow (conditionTrue (check.now f2) check.1 view208 align1 sp2 saved2 (by decide)
    (by simpa using b10) b11) ?_
  rintro ⟨pc, r3, m3⟩ ⟨at3, sp3, g3, c10, c11, mem3⟩
  dsimp only at at3 sp3 g3 c10 c11 mem3
  subst pc m3
  rw [show a.sp - word 208 + 208 = a.sp from down 208] at sp3
  have frameEngine : DisjointRead a.sp 296 vm 440 := by
    simpa [word] using own.frame f (off := 0) (l := 296) (by omega)
  have frameText {b : Word} {k : Nat} (span : Span a.Off b k) : DisjointRead a.sp 296 b k := by
    simpa [word] using f.held.apart (off := 0) (n := 296) span (by omega)
  have upper (off : Nat) (fits : off + 8 ≤ 296) :
      DisjointRead (a.sp - word 208) 208 (a.sp + word off) 8 := by
    have := read.1
    intro i hi
    rw [BitVec.toNat_sub, base 208 (by omega), BitVec.toNat_add, BitVec.toNat_add, word,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  have slot2 (off : Nat) (fits : off + 8 ≤ 296) :
      readLE m2 (a.sp + word off) 8 = readLE m (a.sp + word off) 8 := by
    have gap := frameEngine.flip.field off 8 fits
    exact (keep2 (upper off fits) (gap.storeField 296 8 (by decide))).trans (keep1 gap)
  have field2 (off k : Nat) (fits : off + k ≤ 440) (far : off + k ≤ 296 ∨ 304 ≤ off) :
      readLE m2 (vm + word off) k = readLE m1 (vm + word off) k := by
    refine keep2 (under (own.off.field off k fits)) fun i hi => ?_
    have := own.read.1
    rw [word, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat, show BitVec.toNat (296 : Word) = 296 from rfl]
    omega
  have field1 (off k : Nat) (fits : off + k ≤ 440) (x1 : off + k ≤ 152 ∨ 168 ≤ off)
      (x2 : off + k ≤ 376 ∨ 384 ≤ off) :
      readLE m1 (vm + word off) k = readLE m (vm + word off) k := by
    have away (c : Nat) (hc : c + 8 ≤ off ∨ off + k ≤ c) (lt : c + 8 ≤ 440) :
        DisjointRead (vm + BitVec.ofNat 64 c) 8 (vm + word off) k := by
      intro i hi
      have := own.read.1
      rw [word, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add,
        BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
    rw [mem1]
    exact ((away 152 (by omega) (by decide)).read_store _ _).trans
      (((away 160 (by omega) (by decide)).read_store _ _).trans
        ((away 376 (by omega) (by decide)).read_store _ _))
  have field (off k : Nat) (fits : off + k ≤ 440) (x1 : off + k ≤ 152 ∨ 168 ≤ off)
      (x2 : off + k ≤ 296 ∨ 304 ≤ off) (x3 : off + k ≤ 376 ∨ 384 ≤ off) :
      readLE m2 (vm + word off) k = readLE m (vm + word off) k :=
    (field2 off k fits x2).trans (field1 off k fits x1 x3)
  have rowQ := source.1.field (24 * n) 24 (by omega)
  have header2 : SliceAt m2 (q + word (24 * n)) data (word bytes.length) cap :=
    ⟨(f2.read (rowQ.field 0 8 (by decide))).trans header.1,
      (f2.read (rowQ.field 8 8 (by decide))).trans header.2.1,
      (f2.read (rowQ.field 16 8 (by decide))).trans header.2.2⟩
  refine follow (parseCall (n := n) (q := q) (step.now f2) step.1 (frameText (off step.2.1)) read
    write aligned own.read align sp3 c10 ((slot2 264 (by decide)).trans saved)
    ⟨(field 264 8 (by decide) (by decide) (by decide) (by decide)).trans slice.1,
      (field 272 8 (by decide) (by decide) (by decide) (by decide)).trans slice.2⟩ (by omega)
    header2 source.2.1 source.2.2 (frameText (off source.1)) frameEngine
    ((field 80 2 (by decide) (by decide) (by decide) (by decide)).trans version)) ?_
  rintro ⟨pc, r4, m4⟩ ⟨at4, link4, sp4, g4, d10, d11, d12, d13, mem4⟩
  dsimp only at at4 link4 sp4 g4 d10 d11 d12 d13 mem4
  subst pc
  have writes4 : Framed m2 m4 a.sp 296 := by
    rw [mem4]
    exact Framed.write (off := 112) (by decide) (Framed.write (off := 96) (by decide)
      (Framed.write (off := 216) (by decide) fun _ _ _ => rfl))
  have spare4 (x : Word) (away : a.Off x) : m4 x = m2 x := by
    refine Changes.framed writes4 (List.mem_singleton_self _) x fun r mem => ?_
    obtain rfl := List.mem_singleton.mp mem
    exact f.held.off_base away slots
  obtain ⟨f4, grown4⟩ := f2.quiet (fun x mine => spare4 x (f.held.records x mine))
    fun x mem => spare4 x (f.off x mem)
  have tables4 := tables.after f4.same
  have access := parseAccess f4.rebase deep slots ⟨parser.1, parser.2.1, parser.now f4⟩
    ⟨next.1, next.2.1, next.now f4⟩ tables4 barrier.1 barrier.2.1 script
  have g4' : r4 27 = g := g4.trans (g3.trans (g2.trans (g1.trans thread)))
  obtain ⟨before, t, run, -, final, ⟨back, sp5, g5, nil, -⟩, outer, kept⟩ :=
    Parse.returns_complete (sp := a.sp - word 224) (r := r4) (m := m4) (bytes := bytes)
      (by rw [g4', d11]; exact access) (parser.now f4) (next.now f4) (sp4.trans (down 224).symm)
      d10 d12 (by rw [link4]; decide) (by
        rw [g4', f4.read f.guard.2.2, base 224 (by omega)]
        have := f.bound
        omega) ((f4.read barrier.1).trans barrier.2.2)
      (fun i hi => by rw [d11]; exact (f4.same _ (script.2 i hi)).trans (contents i hi))
      tables4.live size (by rw [d13]; exact fits) (by rw [d13]; exact small) valid
  have spill : Next.frame (a.sp - word 224) = a.sp - word 328 := by
    rw [Next.frame, word, word]
    bv_omega
  rw [spill] at kept
  have read5 {b : Word} {k : Nat} (span : Span a.Off b k) : readLE t.mem b k = readLE m4 b k :=
    kept _ _ (belowFrame f.held span (by omega) (by omega))
      (belowFrame f.held span (by omega) (by omega))
  have byte5 (x : Word) (away : a.Off x) : t.mem x = m4 x := by
    have at_ : Span a.Off x 1 := ⟨x.isLt, fun i hi => by
      obtain rfl : i = 0 := by omega
      simpa using away⟩
    have same := read5 at_
    rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte] at same
    simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) same
  have slot5 (off : Nat) (above : 24 ≤ off) (fits : off + 8 ≤ 296) :
      readLE t.mem (a.sp + word off) 8 = readLE m4 (a.sp + word off) 8 := by
    have := read.1
    refine kept _ _ (fun i hi => ?_) fun i hi => ?_
    · rw [BitVec.toNat_sub, base 224 (by omega), BitVec.toNat_add, BitVec.toNat_add, word,
        BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
    rw [BitVec.toNat_sub, base 328 (by omega), BitVec.toNat_add, BitVec.toNat_add, word,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  have field5 (off k : Nat) (fits : off + k ≤ 440) :
      readLE t.mem (vm + word off) k = readLE m2 (vm + word off) k :=
    (read5 (own.off.field off k fits)).trans (writes4 _ _ (frameEngine.field off k fits))
  obtain ⟨f5, grown5⟩ := f4.quiet (fun x mine => byte5 x (f.held.records x mine))
    fun x mem => byte5 x (f.off x mem)
  have grown1 : H.Grown 0 m m1 :=
    .plain fun x mine => Changes.framed writes1 (List.mem_singleton_self _) x fun r mem => by
      obtain rfl := List.mem_singleton.mp mem
      exact own.records mine
  have own4 (off : Nat) (value : Word) (h : readLE m4 (a.sp + word off) 8 = value)
      (above : 24 ≤ off) (fits : off + 8 ≤ 296) : readLE t.mem (a.sp + word off) 8 = value :=
    (slot5 off above fits).trans h
  refine ⟨t, run.tail final, back.trans link4, sp5.trans (down 224), g5.trans g4', nil, f5,
    by simpa using ((grown1.trans grown2).trans grown4).trans grown5,
    fun x away far => ?_, ?_, ?_, ⟨?_, ?_⟩, fun off k fits x1 x2 x3 => ?_, ⟨?_, ?_, ?_⟩,
    ?_, fun off lo fits => ?_⟩
  · refine (byte5 x away).trans ((spare4 x away).trans ((outer2 x away far).trans ?_))
    refine Changes.framed writes1 (List.mem_singleton_self _) x fun r mem => ?_
    obtain rfl := List.mem_singleton.mp mem
    exact far
  · exact (field5 152 8 (by decide)).trans
      ((field2 152 8 (by decide) (by decide)).trans engine1.2.1)
  · exact (field5 296 8 (by decide)).trans count2
  · exact (field5 160 8 (by decide)).trans
      ((field2 160 8 (by decide) (by decide)).trans engine1.2.2.2.2.1)
  · exact (field5 376 8 (by decide)).trans
      ((field2 376 8 (by decide) (by decide)).trans engine1.2.2.2.2.2)
  · exact (field5 off k fits).trans (field off k fits x1 x2 x3)
  · refine own4 216 _ ?_ (by decide) (by decide)
    rw [mem4]
    simp (disch := decide) only [redeeming, DisjointRead.read_field, Scan.read_eight, word,
      BitVec.ofNat_eq_ofNat]
  · refine own4 96 _ ?_ (by decide) (by decide)
    rw [mem4]
    simp (disch := decide) only [redeeming, DisjointRead.read_field, Scan.read_eight, word,
      BitVec.ofNat_eq_ofNat]
  · refine own4 112 _ ?_ (by decide) (by decide)
    rw [mem4]
    simp (disch := decide) only [redeeming, Scan.read_eight, word, BitVec.ofNat_eq_ofNat]
  · rw [show (224 : Word) = word 224 from rfl, down 224] at outer
    have first := slot2 0 (by decide)
    rw [show a.sp + word 0 = a.sp + 0 from rfl] at first
    refine outer.trans (Eq.trans ?_ (by simpa using first))
    have at_ : readLE m4 (a.sp + 0) 8 = readLE m2 (a.sp + 0) 8 := by
      rw [mem4]
      simp (disch := decide) only [redeeming, DisjointRead.read_field]
    simpa using at_
  · refine (slot5 off (by omega) fits).trans (Eq.trans ?_ (slot2 off fits))
    have away (c : Nat) (hc : c + 8 ≤ 224) :
        DisjointRead (a.sp + BitVec.ofNat 64 c) 8 (a.sp + word off) 8 := by
      intro i hi
      have := read.1
      rw [word, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add,
        BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
    rw [mem4]
    exact ((away 112 (by decide)).read_store _ _).trans
      (((away 96 (by decide)).read_store _ _).trans ((away 216 (by decide)).read_store _ _))

end BtcLean.Impl.ISA.RV64.ScriptHash
