import BtcLean.Impl.ISA.RV64.MethodDropNone
import BtcLean.Impl.ISA.RV64.SetStackSome

/-!
  # setStack for a stack of any depth on RV64

  For an empty stack DropN returns an error, which takes memory from the heap.
  setStack ignores the error and pushes the new items.

  Checked claims:
  * Every run puts the new headers on an empty stack.
  * The same holds for each old depth, with the same bound for the heap.
-/

namespace BtcLean.Impl.ISA.RV64.SavedStack

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Handler (Ground Stage spots)
open BtcLean.Impl.ISA.RV64.ScriptHash (belowFrame)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {G : Ground} {lib : Library} {a : StackArea} {r : Nat → Word} {q link : Word}
  {n k : Nat}

/-- setStack fills an empty stack. -/
theorem setStack_empty (h : Stage G a G.start) (code : RefillCode G.p lib G.H G.I G.start)
    (deep : 304 ≤ a.depth) (slots : 32 ≤ a.top) (ret : r 1 = link) (even : link &&& ~~~1 = link)
    (stack : r 2 = a.sp) (thread : r 27 = G.g) (arg : r 10 = G.vm + 288) (src : r 11 = q)
    (size : r 12 = word n) (count : readLE G.start (G.vm + 296) 8 = 0) (few : n ≤ 1000)
    (source : Span G.I q (24 * n) ∧ Span G.p.readable q (24 * n) ∧ q.toNat % 8 = 0)
    (room : G.H.charge 24 ≤ G.H.room G.start) :
    Served G.p lib (Restocked G a q link n) ⟨btcdRV64SetStackBase, r, G.start⟩ := by
  have f := h.frame
  have wide := h.wide
  have down : a.sp - word 304 + 304 = a.sp := BitVec.sub_add_cancel _ _
  have low := f.held.deep
  have base (k : Nat) (le : k ≤ a.depth) : (a.sp - word k).toNat = a.sp.toNat - k :=
    StackArea.below_nat (by omega)
  have write := f.held.low (k := 304) (n := 336) f.held.write deep (by omega)
  have read := f.held.low (k := 304) (n := 336) f.held.read deep (by omega)
  have lined : (a.sp - word 304).toNat % 8 = 0 := by
    have := f.aligned
    rw [base 304 deep]
    omega
  have below {b : Word} {k : Nat} (span : Span a.Off b k) :
      DisjointRead (a.sp - word 304) 336 b k := belowFrame f.held span deep (by omega)
  have off {b : Word} {k : Nat} (span : Span G.I b k) : Span a.Off b k := span.mono f.off
  have at_ : G.vm + 288 + 8 = G.vm + 296 := BitVec.add_assoc _ _ _
  have length {b : Word} {k : Nat} (span : Span G.I b k) :
      DisjointRead (G.vm + 288 + 8) 8 b k := by
    rw [at_]
    exact fun i lt => h.depth.apart _ (span.2 i lt)
  have rows {b : Word} {k : Nat} (span : Span G.I b k) : DisjointRead G.main (24 * n) b k := by
    have h : DisjointRead G.main (24 * G.rows) b k := fun i lt => h.rows.apart _ (span.2 i lt)
    simpa using h.storeField 0 (24 * n) (by omega)
  have record := h.read.field 288 24 (by decide)
  have recordEven : (G.vm + 288).toNat % 8 = 0 := by
    have := h.lined.1
    rw [BitVec.toNat_add]
    change (G.vm.toNat + 288) % 2 ^ 64 % 8 = 0
    omega
  have recordOff := record_off h
  have recordRows : DisjointRead G.main (24 * n) (G.vm + 288) 24 := by
    simpa using (record_apart h).storeField 0 (24 * n) (by omega)
  have lengthEven : (G.vm + 296).toNat % 8 = 0 := by
    have := h.lined.1
    rw [BitVec.toNat_add]
    change (G.vm.toNat + 296) % 2 ^ 64 % 8 = 0
    omega
  have lengthOff : Span a.Off (G.vm + 288 + 8) 8 := recordOff.field 8 8 (by decide)
  refine .block (setEnter (w := a.sp - word 304) (st := G.vm + 288) (data := q) (n := n) (k := 0)
    code.set.2.2 code.set.1 (below (off code.set.2.1)) (stack.trans down.symm) arg src size write
    lined (by rw [thread]; exact ⟨f.guard.1, f.guard.2.1⟩) (by
      rw [thread, down]
      have := f.bound
      omega) (by rw [at_]; exact ⟨lengthEven, h.depth.read⟩) (below lengthOff)
    (by rw [at_]; exact count))
    fun ⟨pc1, r1, m1⟩ ⟨pc1, link1, sp1, g1, arg1, count1, frame1, back1, slot1, slot2, slot3,
      outer1⟩ => ?_
  dsimp only at pc1 link1 sp1 g1 arg1 count1 frame1 back1 slot1 slot2 slot3 outer1
  subst pc1
  rw [down] at outer1
  have spent1 := refilled_spent h deep slots (fun x one _ _ => frame1 x 1 one) outer1
  have h1 := h.next spent1 (by omega)
  have moved (o : Nat) : a.sp - word 304 + word (192 + o) = a.sp - word 112 + word o := by
    rw [word, word, word, word]
    bv_omega
  have low1 : a.sp - word 304 + 192 = a.sp - word 112 + word 0 := moved 0
  have c1 : GoFrame G.p G.H ⟨a.sp - word 112, a.depth - 112, 144⟩ G.g G.I G.start m1 :=
    h1.frame.callee (k := 112) (d := a.depth - 112) (top := 144) (by omega) (by omega) rfl
  rw [low1, show a.sp - word 112 + word 0 = a.sp - word 112 from BitVec.add_zero _] at sp1
  have enter : GoEnter G.p G.H (a.depth - 112) 24 btcdRV64DropNBase btcdRV64DropN G.I G.start
      ⟨btcdRV64DropNBase, r1, m1⟩ := by
    refine ⟨rfl, code.drop.now h1.frame, by dsimp only; rw [link1]; decide, ?_⟩
    dsimp only
    rw [sp1, g1, thread]
    exact h1.frame.callee (k := 112) (d := a.depth - 112) (top := 24) (by omega) (by omega) rfl
  have room1 := spent1.grown.room
  refine (Method.Drop.drop_none enter code.drop code.errors (by omega) (by
    dsimp only
    rw [count1]
    decide) (by dsimp only; omega)).bind fun ⟨pc2, r2, m2⟩ ⟨back, _, spent2⟩ => ?_
  obtain ⟨at2, sp2, g2⟩ := back
  dsimp only at at2 sp2 g2 spent2
  rw [link1] at at2
  subst at2
  rw [sp1] at sp2 spent2
  have still2 (o : Nat) (fits : o + 8 ≤ 144) (gap : o + 8 ≤ 8 ∨ 24 ≤ o) :
      readLE m2 (a.sp - word 112 + word o) 8 = readLE m1 (a.sp - word 112 + word o) 8 :=
    spent2.read (c1.slot fits) fun p one => by
      obtain rfl := List.mem_singleton.mp one
      exact c1.clear (off := o) (l := 8) (n := 16) (by omega) fits (show 8 + 16 ≤ 144 by decide)
  have up2 : GoSpent G.H a.sp [] (G.H.charge 24) m1 m2 :=
    h1.frame.rise (k := 112) (by omega) spent2 fun p one => by
      obtain rfl := List.mem_singleton.mp one
      exact .inl ⟨8, rfl, show 8 + 16 ≤ 112 by decide⟩
  have h2 := h1.next (o := 8) (n := 24) (up2.wider nofun le_rfl) (by omega)
  have fixed2 {b : Word} {k : Nat} (span : Span G.I b k) : readLE m2 b k = readLE G.start b k :=
    h2.frame.read span
  have back2 : readLE m2 (a.sp - word 304 + 192) 8 = link := by
    rw [low1, still2 0 (by decide) (by decide), ← low1, back1, ret]
  have words2 : readLE m2 (a.sp - word 304 + 312) 8 = G.vm + 288 ∧
      readLE m2 (a.sp - word 304 + 320) 8 = q ∧ readLE m2 (a.sp - word 304 + 328) 8 = word n := by
    rw [show a.sp - word 304 + 312 = a.sp - word 112 + word 120 from moved 120,
      show a.sp - word 304 + 320 = a.sp - word 112 + word 128 from moved 128,
      show a.sp - word 304 + 328 = a.sp - word 112 + word 136 from moved 136,
      still2 120 (by decide) (by decide), still2 128 (by decide) (by decide),
      still2 136 (by decide) (by decide), ← moved 120, ← moved 128, ← moved 136]
    exact ⟨slot1, slot2, slot3⟩
  have fields2 : readLE m2 (G.vm + 288) 8 = G.main ∧ readLE m2 (G.vm + 288 + 8) 8 = word 0 ∧
      readLE m2 (G.vm + 288 + 16) 8 = word G.rows := by
    refine ⟨(fixed2 h.fixed.1).trans h.header.1, ?_, ?_⟩
    · rw [at_, up2.read h1.depth.safe nofun, ← at_, frame1 _ _ (below lengthOff), at_]
      exact count
    · rw [show G.vm + 288 + 16 = G.vm + 304 from BitVec.add_assoc _ _ _]
      exact (fixed2 (front h.fixed.2 (by decide))).trans h.header.2.1
  have flag2 := (fixed2 code.barrier.2.1).trans code.barrier.2.2
  have set2 := code.set.now h2.frame
  obtain ⟨⟨pc3, r3, m3⟩, path3, at3, sp3, g3, count3, fills3, placed3⟩ :=
    setFill (w := a.sp - word 304) (st := G.vm + 288) (data := q) (q := G.main) (cap := word G.rows)
      (n := n) (ra := link) (by exact set2) code.set.1 (sp2.trans (by
        rw [low1]
        exact (BitVec.add_zero _).symm)) read lined back2 even words2 (by omega)
      (by rw [word, BitVec.toNat_ofNat]; omega)
      ⟨record, recordEven, by rw [at_]; exact ⟨lengthEven, h.depth.write⟩⟩ fields2 code.barrier.1
      flag2 source.2.1 source.2.2 (front h.rows.write (by omega)) h.lined.2
      ⟨rows code.set.2.1, length code.set.2.1⟩ ⟨rows code.barrier.2.1, length code.barrier.2.1⟩
      recordRows
      ⟨(below (front h.rows.off (by omega))).flip.field 192 8 (by decide),
        (below lengthOff).flip.field 192 8 (by decide)⟩
      ⟨rows source.1, length source.1⟩
  dsimp only at at3 sp3 g3 count3 fills3 placed3
  rw [down] at sp3
  rw [at_] at count3
  have outer3 : readLE m3 a.sp 8 = readLE m2 a.sp 8 := by
    refine fills3 _ _ ?_ ?_
    · have := (below (front h.rows.off (show 24 * n ≤ 24 * G.rows by omega))).flip.field 304 8
        (by decide)
      rwa [show a.sp - word 304 + BitVec.ofNat 64 304 = a.sp from down] at this
    · have := (below lengthOff).flip.field 304 8 (by decide)
      rwa [show a.sp - word 304 + BitVec.ofNat 64 304 = a.sp from down] at this
  have spent3 := refilled_spent h2 deep slots (fun x _ two three => fills3 x 1
    (by simpa using three.storeField 0 (24 * n) (by omega)) (by rw [at_]; exact two)) outer3
  refine Served.block (post := fun t => t = _) ⟨_, path3, rfl⟩ fun _ eq => Served.done ?_
  subst eq
  refine ⟨at3, sp3, g3.trans (g2.trans (g1.trans thread)), ?_, count3, fun j lt x mem => ?_⟩
  · exact ((spent1.trans (up2.wider nofun le_rfl)).trans spent3).weaken (by omega)
  have ⟨fit, _, _⟩ := small_x mem
  refine (placed3 j lt x mem).trans ?_
  rw [cell mem]
  exact fixed2 (source.1.field _ 8 (by omega))

/-- setStack replaces a stack of any depth. -/
theorem setStack_any (h : Stage G a G.start) (code : RefillCode G.p lib G.H G.I G.start)
    (deep : 304 ≤ a.depth) (slots : 32 ≤ a.top) (ret : r 1 = link) (even : link &&& ~~~1 = link)
    (stack : r 2 = a.sp) (thread : r 27 = G.g) (arg : r 10 = G.vm + 288) (src : r 11 = q)
    (size : r 12 = word n) (count : readLE G.start (G.vm + 296) 8 = word k) (old : k ≤ 1000)
    (few : n ≤ 1000)
    (source : Span G.I q (24 * n) ∧ Span G.p.readable q (24 * n) ∧ q.toNat % 8 = 0)
    (room : G.H.charge 24 ≤ G.H.room G.start) :
    Served G.p lib (Restocked G a q link n) ⟨btcdRV64SetStackBase, r, G.start⟩ := by
  by_cases some_ : 0 < k
  · exact Served.block (setStack_some h code deep slots ret even stack thread arg src size count
      some_ old few source) fun t done => .done done
  obtain rfl : k = 0 := by omega
  exact setStack_empty h code deep slots ret even stack thread arg src size count few source room

end BtcLean.Impl.ISA.RV64.SavedStack
