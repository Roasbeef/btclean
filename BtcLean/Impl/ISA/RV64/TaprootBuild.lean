import BtcLean.Impl.ISA.GoDeeper
import BtcLean.Impl.ISA.RV64.ObjectStore
import BtcLean.Impl.ISA.RV64.ReadyCall
import BtcLean.Impl.ISA.RV64.TaprootChoice

/-!
  # The constructor of a Taproot verifier in btcd on RV64

  newTaprootSigVerifier saves its fourteen arguments, parses the key and the
  signature, allocates a record of 160 bytes and fills it. This module runs
  the instructions between its calls.

  Checked claims:
  * An error of the parse step leaves the function with a nil record.
  * The record holds the arguments and the results of the parse step.
-/

namespace BtcLean.Impl.ISA.RV64.Taproot

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Segwit (Fields Holds Avoid)
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

/-- The linked address of newTaprootSigVerifier. -/
abbrev build : Word := btcdRV64NewTaprootSigVerifierBase

/-- The parts of the stack that the constructor may change. -/
def buildArea : List (Nat × Nat) := [(0, 88), (96, 128)]

/-- The arguments of the constructor in its frame. -/
abbrev saves (link : Word) (r : Nat → Word) : Fields :=
  [(96, 8, r 10), (104, 8, r 11), (160, 8, r 8), (112, 8, r 12), (168, 8, r 9), (120, 8, r 13),
   (176, 8, r 18), (128, 8, r 14), (136, 8, r 15), (200, 8, r 21), (208, 8, r 22), (216, 8, r 23),
   (192, 8, r 20), (184, 8, r 19), (152, 8, r 17), (144, 8, r 16), (0, 8, link)]

/-- The results of the parse step in the frame. -/
abbrev results (kind : UInt8) (ptr len cap : Word) : Fields :=
  [(60, 4, kind.toBitVec.zeroExtend 64), (80, 8, ptr), (64, 8, len), (72, 8, cap)]

variable {p : Permissions} {H : GoHeap} {S sp g link ptr len cap o : Word}
  {D depth cost : Nat} {I : Word → Prop} {start : Memory} {s : State} {l : Fields} {kind : UInt8}
  {r : Nat → Word}

/-- The state of the constructor at one program counter. -/
abbrev InBuild := ReadyIn 224 buildArea

/-- The prologue saves the arguments and calls the parse step. -/
theorem buildEnter (code : Linked p I start (build, btcdRV64NewTaprootSigVerifier))
    (h : GoLocals writerAssert p H ⟨S, D, 136⟩ g I start start [(8, 128)] [] 0 s.mem)
    (deep : 88 ≤ D) (pc : s.pc = build) (stack : s.regs 2 = S) (thread : s.regs 27 = g)
    (ret : s.regs 1 = link) :
    CheckedArrives p s fun u =>
      InBuild p H (S - word 88) g (D - 88) I start start btcdRV64ParseTaprootSigAndPubKeyBase
        (saves link s.regs) 0 u ∧ u.regs 1 = build + 126 ∧ u.regs 10 = s.regs 10 ∧
        u.regs 11 = s.regs 11 ∧ u.regs 12 = s.regs 12 ∧ u.regs 13 = s.regs 13 ∧
        u.regs 14 = s.regs 14 ∧ u.regs 15 = s.regs 15 := by
  refine from_pc pc ?_
  have frame := h.frame
  have text := code.now frame
  have ex := code.1
  have bound := frame.bound
  have guard := frame.guard
  dsimp only at bound text ex
  have seat : GoLocals writerAssert p H ⟨S - word 88, D - 88, 224⟩ g I start start buildArea [] 0
      s.mem := h.deeper (k := 88) deep rfl
  have base : S + -88 = S - word 88 := (BitVec.sub_eq_add_neg _ _).symm
  rv_window text ex
  simp only [stack, thread]
  rw [show readLE s.mem (g + 16) 8 = _ from frame.read guard.2.2]
  refine ⟨⟨guard.1, guard.2.1⟩, ?_⟩
  rw [ite_eq_left (by rw [decide_eq_true_iff]; omega)]
  rv_window text ex
  simp only [stack, ret, base]
  refine linkPut seat code (List.forall_mem_nil _) (by decide) (by decide) fun m0 seat text => ?_
  rv_window text ex
  simp only [stack, ret, base]
  refine linkPut (seat.forget (List.forall_mem_nil _)) code (List.forall_mem_nil _) (by decide)
    (by decide) fun m1 seat text => ?_
  rv_window text ex
  refine put seat code 144 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m2 seat text => ?_
  rv_window text ex
  refine put seat code 152 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m3 seat text => ?_
  rv_window text ex
  refine put seat code 184 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m4 seat text => ?_
  rv_window text ex
  refine put seat code 192 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m5 seat text => ?_
  rv_window text ex
  refine put seat code 216 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m6 seat text => ?_
  rv_window text ex
  refine put seat code 208 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m7 seat text => ?_
  rv_window text ex
  refine put seat code 200 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m8 seat text => ?_
  rv_window text ex
  refine put seat code 136 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m9 seat text => ?_
  rv_window text ex
  refine put seat code 128 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m10 seat text => ?_
  rv_window text ex
  refine put seat code 176 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m11 seat text => ?_
  rv_window text ex
  refine put seat code 120 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m12 seat text => ?_
  rv_window text ex
  refine put seat code 168 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m13 seat text => ?_
  rv_window text ex
  refine put seat code 112 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m14 seat text => ?_
  rv_window text ex
  refine put seat code 160 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m15 seat text => ?_
  rv_window text ex
  refine put seat code 104 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m16 seat text => ?_
  rv_window text ex
  refine put seat code 96 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m17 seat text => ?_
  rv_window text ex
  exact ⟨_, .refl, ⟨by dsimp only; decide, rfl, thread, seat⟩, by change _ + _ = _; decide,
    rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- An error of the parse step leaves the constructor. -/
theorem buildFail (h : InBuild p H sp g depth I start start (build + 126) l cost s)
    (code : Linked p I start (build, btcdRV64NewTaprootSigVerifier)) (error : s.regs 14 ≠ 0)
    (at_ : (0, 8, link) ∈ l) (even : link &&& ~~~1 = link) :
    CheckedArrives p s fun t => t.pc = link ∧ t.regs 2 = sp + 88 ∧ t.regs 27 = g ∧
      t.regs 11 ≠ 0 ∧ t.mem = s.mem := by
  refine from_pc h.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  obtain ⟨get, cell⟩ := h.linkGet at_ (by decide)
  rv_window text ex
  rw [ite_eq_left (by simpa using error)]
  rv_window text ex
  simp only [h.stack, cell]
  exact ⟨get, even, trivial, h.thread, error, trivial⟩

/-- Without an error the constructor asks for the record. -/
theorem buildAsk (h : InBuild p H sp g depth I start start (build + 126) (saves link r) cost s)
    (code : Linked p I start (build, btcdRV64NewTaprootSigVerifier)) (good : s.regs 14 = 0)
    (regs : s.regs 10 = ptr ∧ s.regs 11 = len ∧ s.regs 12 = cap ∧
      s.regs 13 = kind.toBitVec.zeroExtend 64) :
    CheckedArrives p s fun u =>
      InBuild p H sp g depth I start start btcdRV64NewObjectTrampolineBase
        (results kind ptr len cap ++ saves link r) cost u ∧ u.regs 1 = build + 150 ∧
        u.regs 10 = GoType.verifier.base := by
  refine from_pc h.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  have seat := h.locals
  dsimp only at text ex
  rv_window text ex
  rw [ite_eq_right (by rw [good]; decide)]
  rv_window text ex
  simp only [h.stack, regs]
  refine put seat code 72 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m0 seat text => ?_
  rv_window text ex
  simp only [h.stack, regs]
  refine put seat code 64 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m1 seat text => ?_
  rv_window text ex
  simp only [h.stack, regs]
  refine put seat code 80 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m2 seat text => ?_
  rv_window text ex
  simp only [h.stack, regs]
  refine put (x := kind.toBitVec.zeroExtend 64) seat code 60 4 (of_decide_eq_true rfl)
    (by decide) (by decide) (fun _ => (slot_four _ _ _).trans (by bv_decide))
    fun m3 seat text => ?_
  rv_window text ex
  exact ⟨_, .refl, ⟨by dsimp only; decide, h.stack, h.thread, seat⟩, by change _ + _ = _; decide,
    by change _ + _ = _; decide⟩

/-- The fields of a new record. -/
abbrev built (kind : UInt8) (ptr len cap : Word) (r : Nat → Word) : Fields :=
  [(112, 8, r 21), (128, 8, r 23), (120, 8, r 22), (88, 8, r 20), (80, 8, r 19), (136, 8, r 8),
   (152, 8, r 18), (144, 8, r 9), (104, 8, r 17), (96, 8, r 16), (72, 4, kind.toBitVec.zeroExtend
   64), (24, 8, r 13), (40, 8, r 15), (32, 8, r 14), (48, 8, ptr), (64, 8, cap), (56, 8, len), (0,
   8, r 10), (16, 8, r 12), (8, 8, r 11)]

/-- The constructor fills the record and returns it. -/
theorem buildFill (h : InBuild p H sp g depth I start start (build + 150)
      (results kind ptr len cap ++ saves link r) cost s)
    (code : Linked p I start (build, btcdRV64NewTaprootSigVerifier)) (arg : s.regs 10 = o)
    (own : GoLocals.Fresh p H ⟨sp, depth, 224⟩ I start s.mem [(o, 160)]) (align : o.toNat % 8 = 0)
    (quiet : Quiet p I start) (even : link &&& ~~~1 = link) :
    CheckedArrives p s fun t => t.pc = link ∧ t.regs 2 = sp + 88 ∧ t.regs 27 = g ∧
      t.regs 10 = o ∧ t.regs 11 = 0 ∧ Filled o 160 s.mem (built kind ptr len cap r) t.mem := by
  refine from_pc h.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  have mine := (own _ (.head _)).1
  have fill : Filled o 160 s.mem [] s.mem :=
    ⟨.refl, List.forall_mem_nil _, List.forall_mem_nil _⟩
  have cell (f : Nat × Nat × Word) (mem : f ∈ results kind ptr len cap ++ saves link r)
      (inner : f.1 + f.2.1 ≤ 224) {m : Memory} {fs : Fields} (fill : Filled o 160 s.mem fs m) :
      readLE m (sp + word f.1) f.2.1 = f.2.2 :=
    (fill.writes.read (.single (mine.frame h.locals.frame inner).flip)).trans (h.know f mem)
  have off {m : Memory} {fs : Fields} (fill : Filled o 160 s.mem fs m) :
      readLE m btcdRV64Barrier 4 = 0 :=
    (fill.writes.read (mine.spare (quiet.1.mono fun _ h => h.2))).trans
      ((h.locals.frame.read (quiet.1.mono fun _ h => h.2)).trans quiet.2)
  rv_window text ex
  simp only [h.stack, arg, show readLE s.mem (sp + 104) 8 = r 11 from
    cell (104, 8, _) (by field_mem) (by change 112 ≤ 224; decide) fill]
  refine ⟨h.get (by decide), fill.put (x := r 11) mine align code.2.1 text 8 8 (by decide)
    (by simp [Avoid]) (by decide) (fun _ => Scan.read_eight _ _ _) fun m0 fill text => ?_⟩
  rv_window text ex
  simp only [h.stack, arg, show readLE m0 (sp + 112) 8 = r 12 from
    cell (112, 8, _) (by field_mem) (by change 120 ≤ 224; decide) fill]
  refine ⟨h.get (by decide), fill.put (x := r 12) mine align code.2.1 text 16 8 (by decide)
    (by simp [Avoid]) (by decide) (fun _ => Scan.read_eight _ _ _) fun m1 fill text => ?_⟩
  rv_window text ex
  rw [show build + (8155298#64 + -234) = btcdRV64Barrier by decide, off fill]
  refine ⟨⟨by decide, quiet.1.mono fun _ h => h.1⟩, ?_⟩
  rw [ite_eq_right (by decide)]
  rv_window text ex
  simp only [h.stack, show readLE m1 (sp + 96) 8 = r 10 from
    cell (96, 8, _) (by field_mem) (by change 104 ≤ 224; decide) fill,
    show readLE m1 (sp + 80) 8 = ptr from
    cell (80, 8, _) (by field_mem) (by change 88 ≤ 224; decide) fill,
    show readLE m1 (sp + 120) 8 = r 13 from
    cell (120, 8, _) (by field_mem) (by change 128 ≤ 224; decide) fill,
    show readLE m1 (sp + 144) 8 = r 16 from
    cell (144, 8, _) (by field_mem) (by change 152 ≤ 224; decide) fill]
  refine ⟨h.get (by decide), h.get (by decide), h.get (by decide), h.get (by decide), ?_⟩
  rv_window text ex
  simp only [arg]
  refine fill.putBase (x := r 10) mine align code.2.1 text 8 (by decide)
    (by simp [Avoid]) (by decide) (fun _ => Scan.read_eight _ _ _) fun m2 fill text => ?_
  rv_window text ex
  simp only [h.stack, arg, show readLE m2 (sp + 64) 8 = len from
    cell (64, 8, _) (by field_mem) (by change 72 ≤ 224; decide) fill]
  refine ⟨h.get (by decide), fill.put (x := len) mine align code.2.1 text 56 8 (by decide)
    (by simp [Avoid]) (by decide) (fun _ => Scan.read_eight _ _ _) fun m3 fill text => ?_⟩
  rv_window text ex
  simp only [h.stack, arg, show readLE m3 (sp + 72) 8 = cap from
    cell (72, 8, _) (by field_mem) (by change 80 ≤ 224; decide) fill]
  refine ⟨h.get (by decide), fill.put (x := cap) mine align code.2.1 text 64 8 (by decide)
    (by simp [Avoid]) (by decide) (fun _ => Scan.read_eight _ _ _) fun m4 fill text => ?_⟩
  rv_window text ex
  simp only [arg]
  refine fill.put (x := ptr) mine align code.2.1 text 48 8 (by decide)
    (by simp [Avoid]) (by decide) (fun _ => Scan.read_eight _ _ _) fun m5 fill text => ?_
  rv_window text ex
  simp only [h.stack, arg, show readLE m5 (sp + 128) 8 = r 14 from
    cell (128, 8, _) (by field_mem) (by change 136 ≤ 224; decide) fill]
  refine ⟨h.get (by decide), fill.put (x := r 14) mine align code.2.1 text 32 8 (by decide)
    (by simp [Avoid]) (by decide) (fun _ => Scan.read_eight _ _ _) fun m6 fill text => ?_⟩
  rv_window text ex
  simp only [h.stack, arg, show readLE m6 (sp + 136) 8 = r 15 from
    cell (136, 8, _) (by field_mem) (by change 144 ≤ 224; decide) fill]
  refine ⟨h.get (by decide), fill.put (x := r 15) mine align code.2.1 text 40 8 (by decide)
    (by simp [Avoid]) (by decide) (fun _ => Scan.read_eight _ _ _) fun m7 fill text => ?_⟩
  rv_window text ex
  simp only [arg]
  refine fill.put (x := r 13) mine align code.2.1 text 24 8 (by decide)
    (by simp [Avoid]) (by decide) (fun _ => Scan.read_eight _ _ _) fun m8 fill text => ?_
  rv_window text ex
  simp only [h.stack, arg, show readLE m8 (sp + 60) 4 = kind.toBitVec.zeroExtend 64 from
    cell (60, 4, _) (by field_mem) (by change 64 ≤ 224; decide) fill]
  refine ⟨h.get (by decide), fill.put (x := kind.toBitVec.zeroExtend 64) mine align
    code.2.1 text 72 4 (by decide) (by simp [Avoid]) (by decide)
    (fun _ => (slot_four _ _ _).trans (by bv_decide)) fun m9 fill text => ?_⟩
  rv_window text ex
  simp only [arg]
  refine fill.put (x := r 16) mine align code.2.1 text 96 8 (by decide)
    (by simp [Avoid]) (by decide) (fun _ => Scan.read_eight _ _ _) fun m10 fill text => ?_
  rv_window text ex
  simp only [h.stack, arg, show readLE m10 (sp + 152) 8 = r 17 from
    cell (152, 8, _) (by field_mem) (by change 160 ≤ 224; decide) fill]
  refine ⟨h.get (by decide), fill.put (x := r 17) mine align code.2.1 text 104 8 (by decide)
    (by simp [Avoid]) (by decide) (fun _ => Scan.read_eight _ _ _) fun m11 fill text => ?_⟩
  rv_window text ex
  simp only [h.stack, arg, show readLE m11 (sp + 168) 8 = r 9 from
    cell (168, 8, _) (by field_mem) (by change 176 ≤ 224; decide) fill]
  refine ⟨h.get (by decide), fill.put (x := r 9) mine align code.2.1 text 144 8 (by decide)
    (by simp [Avoid]) (by decide) (fun _ => Scan.read_eight _ _ _) fun m12 fill text => ?_⟩
  rv_window text ex
  simp only [h.stack, arg, show readLE m12 (sp + 176) 8 = r 18 from
    cell (176, 8, _) (by field_mem) (by change 184 ≤ 224; decide) fill]
  refine ⟨h.get (by decide), fill.put (x := r 18) mine align code.2.1 text 152 8 (by decide)
    (by simp [Avoid]) (by decide) (fun _ => Scan.read_eight _ _ _) fun m13 fill text => ?_⟩
  rv_window text ex
  rw [show build + (8155414#64 + -350) = btcdRV64Barrier by decide, off fill]
  refine ⟨⟨by decide, quiet.1.mono fun _ h => h.1⟩, ?_⟩
  rw [ite_eq_right (by decide)]
  rv_window text ex
  simp only [h.stack, show readLE m13 (sp + 160) 8 = r 8 from
    cell (160, 8, _) (by field_mem) (by change 168 ≤ 224; decide) fill,
    show readLE m13 (sp + 184) 8 = r 19 from
    cell (184, 8, _) (by field_mem) (by change 192 ≤ 224; decide) fill,
    show readLE m13 (sp + 192) 8 = r 20 from
    cell (192, 8, _) (by field_mem) (by change 200 ≤ 224; decide) fill,
    show readLE m13 (sp + 200) 8 = r 21 from
    cell (200, 8, _) (by field_mem) (by change 208 ≤ 224; decide) fill]
  refine ⟨h.get (by decide), h.get (by decide), h.get (by decide), h.get (by decide), ?_⟩
  rv_window text ex
  simp only [arg]
  refine fill.put (x := r 8) mine align code.2.1 text 136 8 (by decide)
    (by simp [Avoid]) (by decide) (fun _ => Scan.read_eight _ _ _) fun m14 fill text => ?_
  rv_window text ex
  simp only [arg]
  refine fill.put (x := r 19) mine align code.2.1 text 80 8 (by decide)
    (by simp [Avoid]) (by decide) (fun _ => Scan.read_eight _ _ _) fun m15 fill text => ?_
  rv_window text ex
  simp only [arg]
  refine fill.put (x := r 20) mine align code.2.1 text 88 8 (by decide)
    (by simp [Avoid]) (by decide) (fun _ => Scan.read_eight _ _ _) fun m16 fill text => ?_
  rv_window text ex
  simp only [h.stack, arg, show readLE m16 (sp + 208) 8 = r 22 from
    cell (208, 8, _) (by field_mem) (by change 216 ≤ 224; decide) fill]
  refine ⟨h.get (by decide), fill.put (x := r 22) mine align code.2.1 text 120 8 (by decide)
    (by simp [Avoid]) (by decide) (fun _ => Scan.read_eight _ _ _) fun m17 fill text => ?_⟩
  rv_window text ex
  simp only [h.stack, arg, show readLE m17 (sp + 216) 8 = r 23 from
    cell (216, 8, _) (by field_mem) (by change 224 ≤ 224; decide) fill]
  refine ⟨h.get (by decide), fill.put (x := r 23) mine align code.2.1 text 128 8 (by decide)
    (by simp [Avoid]) (by decide) (fun _ => Scan.read_eight _ _ _) fun m18 fill text => ?_⟩
  rv_window text ex
  simp only [arg]
  refine fill.put (x := r 21) mine align code.2.1 text 112 8 (by decide)
    (by simp [Avoid]) (by decide) (fun _ => Scan.read_eight _ _ _) fun m19 fill text => ?_
  have back : readLE m19 sp 8 = link := by
    have := cell (0, 8, link) (by field_mem) (by change 8 ≤ 224; decide) fill
    rwa [show sp + word 0 = sp from BitVec.add_zero _] at this
  rv_window text ex
  simp only [h.stack, back]
  exact ⟨(h.linkGet (link := link) (by field_mem) (by decide)).1, even, trivial, h.thread, arg,
    trivial, fill⟩

end BtcLean.Impl.ISA.RV64.Taproot
