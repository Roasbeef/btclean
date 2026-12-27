import BtcLean.Impl.ISA.RV64.ConditionServed
import BtcLean.Impl.ISA.RV64.ParseServed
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
  have aligned := f.aligned
  have read : Span p.readable a.sp 296 := front (f.held.base f.held.read) slots
  have write : Span p.writable a.sp 296 := front (f.held.base f.held.write) slots
  have code {b : Word} {k : Nat} (span : Span I b k) : DisjointRead vm 440 b k :=
    fun i hi => own.apart _ (span.2 i hi)
  have off {b : Word} {k : Nat} (span : Span I b k) : Span a.Off b k := span.mono f.off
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
  have grown1 : H.Grown 0 m m1 :=
    .plain fun x mine => Changes.framed writes1 (List.mem_singleton_self _) x fun r mem => by
      obtain rfl := List.mem_singleton.mp mem
      exact own.records mine
  have keep1 {b : Word} {k : Nat} (gap : DisjointRead vm 440 b k) : readLE m1 b k = readLE m b k :=
    writes1 _ _ gap
  have rowGap : DisjointRead vm 440 (StackPush.slot main d) 24 :=
    apart.flip.field (24 * d) 24 (by omega)
  have engine1 : SliceAt m1 (vm + 288) main (word (d + 1)) 1003 ∧ readLE m1 (vm + 152) 8 = 2 ∧
      readLE m1 (vm + 136) 8 = 2 ∧ readLE m1 (vm + 424) 8 = 0 ∧
      readLE m1 (vm + 160) 8 = 0 ∧ readLE m1 (vm + 376) 8 = 0 := by
    rw [mem1]
    simp only [SliceAt, BitVec.add_assoc] at stack ⊢
    simp (disch := decide) only [checking, Execute.resetCounters, DisjointRead.read_field,
      Scan.read_eight]
    exact ⟨stack, trivial, index.2, untapped, trivial, trivial⟩
  have last1 : SliceAt m1 (StackPush.slot main d) buf (word item.length) icap :=
    ⟨(keep1 (rowGap.field 0 8 (by decide))).trans last.1,
      (keep1 (rowGap.field 8 8 (by decide))).trans last.2.1,
      (keep1 (rowGap.field 16 8 (by decide))).trans last.2.2⟩
  have at1 {t : Word × Array (BitVec 8)} (l : Linked p I m t) : Linked p I m1 t :=
    ⟨l.1, l.2.1, l.now f1⟩
  refine follow (conditionRun f1.rebase own1 align (items.after grown1) mainAligned (by omega)
    (at1 check) (at1 pop) (at1 nip) link1 (by decide) sp1 (g1.trans thread) ⟨a10, a11⟩
    ⟨engine1.2.1, engine1.2.2.1⟩ engine1.2.2.2.1 bound engine1.1 last1 result
    (fun j hj => (f1.same _ (result.1.2 j hj)).trans (view j hj)) yes limit) ?_
  rintro ⟨pc, r2, m2⟩ done
  obtain ⟨at2, sp2, g2, c10, f2, grown2, outer2, count2, field2, slots2⟩ := done
  dsimp only at at2 sp2 g2 c10 f2 grown2 outer2 count2 field2 slots2
  subst pc
  have f2 : GoFrame p H a g I m m2 :=
    { f2 with
      bound := f.bound
      mark := f.mark
      same := fun x mem => (f2.same x mem).trans (f1.same x mem) }
  have frameEngine : DisjointRead a.sp 296 vm 440 := by
    simpa [word] using own.frame f (off := 0) (l := 296) (by omega)
  have frameText {b : Word} {k : Nat} (span : Span a.Off b k) : DisjointRead a.sp 296 b k := by
    simpa [word] using f.held.apart (off := 0) (n := 296) span (by omega)
  have slot2 (off : Nat) (fits : off + 8 ≤ 296) :
      readLE m2 (a.sp + word off) 8 = readLE m (a.sp + word off) 8 :=
    (slots2 off (by omega)).trans (keep1 (frameEngine.flip.field off 8 fits))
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
    write aligned own.read align sp2 c10 ((slot2 264 (by decide)).trans saved)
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
  have at4 {t : Word × Array (BitVec 8)} (l : Linked p I m t) : Linked p I m4 t :=
    ⟨l.1, l.2.1, l.now f4⟩
  refine follow (parseRun (bytes := bytes) f4.rebase deep slots (at4 parser) (at4 next)
    (tables.after f4.same) ⟨barrier.1, barrier.2.1, (f4.read barrier.1).trans barrier.2.2⟩ link4
    (by decide) sp4 (g4.trans g2) d10 d11 d12 d13 script
    (fun i hi => (f4.same _ (script.2 i hi)).trans (contents i hi)) size fits small valid) ?_
  rintro t ⟨at5, sp5, g5, nil, f5, grown5, byte5, slot5⟩
  have f5 : GoFrame p H a g I m t.mem :=
    { f5 with
      bound := f.bound
      mark := f.mark
      same := fun x mem => (f5.same x mem).trans (f4.same x mem) }
  have field5 (off k : Nat) (fits : off + k ≤ 440) :
      readLE t.mem (vm + word off) k = readLE m2 (vm + word off) k :=
    (Taproot.read_kept byte5 (own.off.field off k fits)).trans
      (writes4 _ _ (frameEngine.field off k fits))
  have own4 (off : Nat) (value : Word) (h : readLE m4 (a.sp + word off) 8 = value)
      (above : 24 ≤ off) (fits : off + 8 ≤ 296) : readLE t.mem (a.sp + word off) 8 = value :=
    (slot5 off (.inr above) (by omega)).trans h
  refine ⟨t, .refl, at5, sp5, g5, nil, f5,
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
  · have base := slot5 0 (.inl rfl) (by omega)
    have first := slot2 0 (by decide)
    simp only [word, BitVec.add_zero] at base first
    refine base.trans (Eq.trans ?_ first)
    have at_ : readLE m4 (a.sp + 0) 8 = readLE m2 (a.sp + 0) 8 := by
      rw [mem4]
      simp (disch := decide) only [redeeming, DisjointRead.read_field]
    simpa using at_
  · refine (slot5 off (.inr (by omega)) (by omega)).trans (Eq.trans ?_ (slot2 off fits))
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
