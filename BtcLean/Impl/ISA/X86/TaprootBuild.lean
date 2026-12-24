import BtcLean.Impl.ISA.X86.ExecuteEntry
import BtcLean.Impl.ISA.X86.ObjectStore
import BtcLean.Impl.ISA.X86.ReadyCall
import BtcLean.Impl.ISA.X86.TaprootChoice
import BtcLean.Impl.ISA.X86.TaprootStage

/-!
  # The constructor of a Taproot verifier in btcd on x86-64

  newTaprootSigVerifier takes nine arguments in registers and seven on the
  stack. It saves the registers, parses the key and the signature, allocates a
  record of 160 bytes and fills it. This module runs the instructions between
  its calls.

  Checked claims:
  * An error of the parse step leaves the function with a nil record.
  * The record holds the arguments and the results of the parse step.
-/

namespace BtcLean.Impl.ISA.X86.Taproot

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Segwit (Fields Holds Avoid)
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

/-- The linked address of newTaprootSigVerifier. -/
abbrev build : Word := btcdAMD64NewTaprootSigVerifierBase

/-- The parts of the stack that the constructor may change. -/
def buildArea : List (Nat × Nat) := [(0, 96), (152, 72)]

/-- The arguments of the constructor on the stack of its caller. -/
abbrev stacked (w : Nat → Word) : Fields :=
  [(0, 8, w 0), (8, 8, w 1), (16, 8, w 2), (24, 8, w 3), (32, 8, w 4), (40, 8, w 5), (48, 8, w 6)]

/-- The same arguments in the frame of the constructor. -/
abbrev lent (link : Word) (w : Nat → Word) : Fields :=
  [(88, 8, link), (96, 8, w 0), (104, 8, w 1), (112, 8, w 2), (120, 8, w 3), (128, 8, w 4),
    (136, 8, w 5), (144, 8, w 6)]

/-- The arguments of the constructor in its frame. -/
abbrev saves (link : Word) (r w : Nat → Word) : Fields :=
  (152, 8, r 0) :: (160, 8, r 3) :: (168, 8, r 1) :: (176, 8, r 7) :: (184, 8, r 6) ::
    (192, 8, r 8) :: (216, 8, r 11) :: (208, 8, r 10) :: (200, 8, r 9) :: lent link w

/-- The results of the parse step in the frame. -/
abbrev results (kind : UInt8) (ptr len cap : Word) : Fields :=
  [(52, 4, kind.toBitVec.zeroExtend 64), (72, 8, ptr), (56, 8, len), (64, 8, cap)]

variable {p : Permissions} {H : GoHeap} {S sp g link ptr len cap o : Word}
  {D depth cost : Nat} {I : Word → Prop} {start : Memory} {s : State} {l : Fields} {kind : UInt8}
  {r w : Nat → Word}

/-- The state of the constructor with one control state. -/
abbrev InBuild := ReadyIn 224 buildArea

/-- The prologue saves the arguments and calls the parse step. -/
theorem buildEnter (user : Canonical p)
    (code : Linked p I start (build, btcdAMD64NewTaprootSigVerifier))
    (h : GoLocals writerAssert p H ⟨S, D, 128⟩ g I start start [(56, 72)] (stacked w) 0 s.mem)
    (deep : 104 ≤ D) (call : Calls build link S g s) :
    CheckedArrives p s fun u =>
      InBuild p H (S - word 96) g (D - 96) I start start
        (Calls btcdAMD64ParseTaprootSigAndPubKeyBase (build + 95) (S - word 96) g)
        (saves link s.regs w) 0 u ∧ u.regs 0 = s.regs 0 ∧ u.regs 3 = s.regs 3 ∧
        u.regs 1 = s.regs 1 ∧ u.regs 7 = s.regs 7 ∧ u.regs 6 = s.regs 6 ∧
        u.regs 8 = s.regs 8 := by
  have run := call.run
  refine from_pc run.pc ?_
  have frame := h.frame
  have text := code.now frame
  have ex := code.1
  have bound := frame.bound
  have guard := frame.guard
  dsimp only at bound text ex
  have less : (S - 8).toNat = S.toNat - 8 := StackArea.below_nat (k := 8) (by omega)
  have bp : S - 8 - 8 = S - word 96 + word 80 := by simp only [word]; bv_decide
  have base : S - word 96 + word 80 - 80 = S - word 96 := by simp only [word]; bv_decide
  have low : GoLocals writerAssert p H ⟨S - word 96, D - 96, 224⟩ g I start start buildArea
      (lent link w) 0 s.mem := opened call h 96 (by omega) rfl
  x86_block text
  simp only [zeroAdd, run.stack, run.thread]
  rw [show readLE s.mem (g + 16) 8 = _ from frame.read guard.2.2]
  refine ⟨user.read guard.2.1, ?_⟩
  erw [ite_eq_right (Execute.above (by rw [less]; omega))]
  x86_block text
  simp only [run.stack, bp]
  refine put user low code 80 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m0 seat text => ?_
  have seat := seat.forget (l' := lent link w) fun _ => .tail _
  x86_block text
  simp only [zeroAdd, base]
  refine put user seat code 200 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m1 seat text => ?_
  x86_block text
  simp only [zeroAdd]
  refine put user seat code 208 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m2 seat text => ?_
  x86_block text
  simp only [zeroAdd]
  refine put user seat code 216 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m3 seat text => ?_
  x86_block text
  simp only [zeroAdd]
  refine put user seat code 192 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m4 seat text => ?_
  x86_block text
  simp only [zeroAdd]
  refine put user seat code 184 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m5 seat text => ?_
  x86_block text
  simp only [zeroAdd]
  refine put user seat code 176 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m6 seat text => ?_
  x86_block text
  simp only [zeroAdd]
  refine put user seat code 168 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m7 seat text => ?_
  x86_block text
  simp only [zeroAdd]
  refine put user seat code 160 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m8 seat text => ?_
  x86_block text
  simp only [zeroAdd]
  refine put user seat code 152 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m9 seat text => ?_
  x86_block text
  exact ⟨below user seat.frame (by omega), by dsimp only; decide, _, .refl,
    ⟨.of (m := m9) (enters% run) (by decide), by exact seat.called (by omega)⟩,
    rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- An error of the parse step leaves the constructor. -/
theorem buildFail (user : Canonical p)
    (h : InBuild p H sp g depth I start start (Runs (build + 95) sp g) l cost s)
    (code : Linked p I start (build, btcdAMD64NewTaprootSigVerifier)) (error : s.regs 6 ≠ 0)
    (at_ : (88, 8, link) ∈ l) (canonical : link.toNat < 2 ^ 47) :
    CheckedArrives p s fun t => Runs link (sp + 96) g t ∧ t.regs 3 ≠ 0 ∧ t.mem = s.mem := by
  have run := h.run
  refine from_pc run.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  have back : readLE s.mem (sp + 88) 8 = link := h.know (88, 8, _) at_
  x86_block text
  rw [ite_eq_left (by simpa using error)]
  x86_block text
  simp only [run.stack]
  exact ⟨h.get user (q := 80) (by decide), h.get user (q := 88) (by decide),
    by erw [back]; exact canonical, ⟨back, rfl, run.thread, run.low, run.high⟩, error⟩

/-- Without an error the constructor asks for the record. -/
theorem buildAsk (user : Canonical p)
    (h : InBuild p H sp g depth I start start (Runs (build + 95) sp g) (saves link r w) cost s)
    (code : Linked p I start (build, btcdAMD64NewTaprootSigVerifier)) (good : s.regs 6 = 0)
    (deep : 8 ≤ depth) (regs : s.regs 0 = ptr ∧ s.regs 3 = len ∧ s.regs 1 = cap ∧
      s.regs 7 = kind.toBitVec.zeroExtend 64) :
    CheckedArrives p s fun u =>
      InBuild p H sp g depth I start start (Calls btcdAMD64NewObjectBase (build + 136) sp g)
        (results kind ptr len cap ++ saves link r w) cost u ∧
        u.regs 0 = GoType.verifier.base := by
  have run := h.run
  refine from_pc run.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  have seat := h.locals
  dsimp only at text ex
  x86_block text
  rw [ite_eq_right (by rw [good]; decide)]
  x86_block text
  simp only [zeroAdd, run.stack, regs]
  refine put user seat code 64 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m0 seat text => ?_
  x86_block text
  simp only [zeroAdd, run.stack, regs]
  refine put user seat code 56 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m1 seat text => ?_
  x86_block text
  simp only [zeroAdd, run.stack, regs]
  refine put user seat code 72 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m2 seat text => ?_
  x86_block text
  simp only [zeroAdd, run.stack, regs]
  refine put (x := kind.toBitVec.zeroExtend 64) user seat code 52 4 (of_decide_eq_true rfl)
    (by decide) (fun _ => (RV64.slot_four _ _ _).trans (by bv_decide)) fun m3 seat text => ?_
  x86_block text
  simp only [run.stack]
  exact ⟨below user seat.frame deep, by dsimp only; decide, _, .refl,
    ⟨.of (m := m3) (enters% run) (by decide), by exact seat.called deep⟩,
    by change _ + _ = _; decide⟩

/-- The fields of a new record. -/
abbrev built (kind : UInt8) (ptr len cap : Word) (r w : Nat → Word) : Fields :=
  [(112, 8, w 4), (128, 8, w 6), (120, 8, w 5), (88, 8, w 3), (80, 8, r 11), (136, 8, w 0),
    (152, 8, w 2), (144, 8, w 1), (104, 8, r 10), (96, 8, r 9),
    (72, 4, kind.toBitVec.zeroExtend 64), (24, 8, r 7), (40, 8, r 8), (32, 8, r 6), (48, 8, ptr),
    (64, 8, cap), (56, 8, len), (0, 8, r 0), (16, 8, r 1), (8, 8, r 3)]

/-- The constructor fills the record and returns it. -/
theorem buildFill (user : Canonical p)
    (h : InBuild p H sp g depth I start start (Runs (build + 136) sp g)
      (results kind ptr len cap ++ saves link r w) cost s)
    (code : Linked p I start (build, btcdAMD64NewTaprootSigVerifier)) (arg : s.regs 0 = o)
    (own : GoLocals.Fresh p H ⟨sp, depth, 224⟩ I start s.mem [(o, 160)])
    (quiet : Quiet p I start) (canonical : link.toNat < 2 ^ 47) :
    CheckedArrives p s fun t => Runs link (sp + 96) g t ∧ t.regs 0 = o ∧ t.regs 3 = 0 ∧
      Filled o 160 s.mem (built kind ptr len cap r w) t.mem := by
  have run := h.run
  refine from_pc run.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  have mine := (own _ (.head _)).1
  have stores : Filled o 160 s.mem [] s.mem :=
    ⟨.refl, List.forall_mem_nil _, List.forall_mem_nil _⟩
  have cell (f : Nat × Nat × Word) (mem : f ∈ results kind ptr len cap ++ saves link r w)
      (inner : f.1 + f.2.1 ≤ 224) {m : Memory} {fs : Fields} (fill : Filled o 160 s.mem fs m) :
      readLE m (sp + word f.1) f.2.1 = f.2.2 :=
    (fill.writes.read (.single (mine.frame h.locals.frame inner).flip)).trans (h.know f mem)
  have off {m : Memory} {fs : Fields} (fill : Filled o 160 s.mem fs m) :
      readLE m btcdAMD64Barrier 4 = 0 :=
    (fill.writes.read (mine.spare (quiet.1.mono fun _ h => h.2))).trans
      ((h.locals.frame.read (quiet.1.mono fun _ h => h.2)).trans quiet.2)
  x86_block text
  simp only [zeroAdd, run.stack, arg, show readLE s.mem (sp + 160) 8 = r 3 from
    cell (160, 8, _) (by field_mem) (by change 168 ≤ 224; decide) stores]
  refine ⟨h.get user (by decide), fill (x := r 3) user stores mine code.2.1 text 8 8
    (by simp [Avoid]) (by decide) (fun _ => Scan.read_eight _ _ _) fun m0 stores text => ?_⟩
  x86_block text
  simp only [zeroAdd, run.stack, arg, show readLE m0 (sp + 168) 8 = r 1 from
    cell (168, 8, _) (by field_mem) (by change 176 ≤ 224; decide) stores]
  refine ⟨h.get user (by decide), fill (x := r 1) user stores mine code.2.1 text 16 8
    (by simp [Avoid]) (by decide) (fun _ => Scan.read_eight _ _ _) fun m1 stores text => ?_⟩
  x86_block text
  rw [show build + (160#64 + (7#64 + 8629897)) = btcdAMD64Barrier by decide, off stores]
  refine ⟨user.read (quiet.1.mono fun _ h => h.1), ?_⟩
  rw [ite_eq_right (by decide)]
  x86_block text
  simp only [zeroAdd, run.stack, show readLE m1 (sp + 152) 8 = r 0 from
    cell (152, 8, _) (by field_mem) (by change 160 ≤ 224; decide) stores,
    show readLE m1 (sp + 72) 8 = ptr from
    cell (72, 8, _) (by field_mem) (by change 80 ≤ 224; decide) stores,
    show readLE m1 (sp + 176) 8 = r 7 from
    cell (176, 8, _) (by field_mem) (by change 184 ≤ 224; decide) stores,
    show readLE m1 (sp + 200) 8 = r 9 from
    cell (200, 8, _) (by field_mem) (by change 208 ≤ 224; decide) stores]
  refine ⟨h.get user (by decide), h.get user (by decide), h.get user (by decide),
    h.get user (by decide), ?_⟩
  x86_block text
  simp only [zeroAdd, addZero, arg]
  refine fillBase (x := r 0) user stores mine code.2.1 text 8
    (by simp [Avoid]) (by decide) (fun _ => Scan.read_eight _ _ _) fun m2 stores text => ?_
  x86_block text
  simp only [zeroAdd, run.stack, arg, show readLE m2 (sp + 56) 8 = len from
    cell (56, 8, _) (by field_mem) (by change 64 ≤ 224; decide) stores]
  refine ⟨h.get user (by decide), fill (x := len) user stores mine code.2.1 text 56 8
    (by simp [Avoid]) (by decide) (fun _ => Scan.read_eight _ _ _) fun m3 stores text => ?_⟩
  x86_block text
  simp only [zeroAdd, run.stack, arg, show readLE m3 (sp + 64) 8 = cap from
    cell (64, 8, _) (by field_mem) (by change 72 ≤ 224; decide) stores]
  refine ⟨h.get user (by decide), fill (x := cap) user stores mine code.2.1 text 64 8
    (by simp [Avoid]) (by decide) (fun _ => Scan.read_eight _ _ _) fun m4 stores text => ?_⟩
  x86_block text
  simp only [zeroAdd, arg]
  refine fill (x := ptr) user stores mine code.2.1 text 48 8
    (by simp [Avoid]) (by decide) (fun _ => Scan.read_eight _ _ _) fun m5 stores text => ?_
  x86_block text
  simp only [zeroAdd, run.stack, arg, show readLE m5 (sp + 184) 8 = r 6 from
    cell (184, 8, _) (by field_mem) (by change 192 ≤ 224; decide) stores]
  refine ⟨h.get user (by decide), fill (x := r 6) user stores mine code.2.1 text 32 8
    (by simp [Avoid]) (by decide) (fun _ => Scan.read_eight _ _ _) fun m6 stores text => ?_⟩
  x86_block text
  simp only [zeroAdd, run.stack, arg, show readLE m6 (sp + 192) 8 = r 8 from
    cell (192, 8, _) (by field_mem) (by change 200 ≤ 224; decide) stores]
  refine ⟨h.get user (by decide), fill (x := r 8) user stores mine code.2.1 text 40 8
    (by simp [Avoid]) (by decide) (fun _ => Scan.read_eight _ _ _) fun m7 stores text => ?_⟩
  x86_block text
  simp only [zeroAdd, arg]
  refine fill (x := r 7) user stores mine code.2.1 text 24 8
    (by simp [Avoid]) (by decide) (fun _ => Scan.read_eight _ _ _) fun m8 stores text => ?_
  x86_block text
  simp only [zeroAdd, run.stack, arg, show readLE m8 (sp + 52) 4 = kind.toBitVec.zeroExtend 64 from
    cell (52, 4, _) (by field_mem) (by change 56 ≤ 224; decide) stores]
  refine ⟨h.get user (by decide), fill (x := kind.toBitVec.zeroExtend 64) user stores mine
    code.2.1 text 72 4 (by simp [Avoid]) (by decide)
    (fun _ => (RV64.slot_four _ _ _).trans (by bv_decide)) fun m9 stores text => ?_⟩
  x86_block text
  simp only [zeroAdd, arg]
  refine fill (x := r 9) user stores mine code.2.1 text 96 8
    (by simp [Avoid]) (by decide) (fun _ => Scan.read_eight _ _ _) fun m10 stores text => ?_
  x86_block text
  simp only [zeroAdd, run.stack, arg, show readLE m10 (sp + 208) 8 = r 10 from
    cell (208, 8, _) (by field_mem) (by change 216 ≤ 224; decide) stores]
  refine ⟨h.get user (by decide), fill (x := r 10) user stores mine code.2.1 text 104 8
    (by simp [Avoid]) (by decide) (fun _ => Scan.read_eight _ _ _) fun m11 stores text => ?_⟩
  x86_block text
  simp only [zeroAdd, run.stack, arg, show readLE m11 (sp + 104) 8 = w 1 from
    cell (104, 8, _) (by field_mem) (by change 112 ≤ 224; decide) stores]
  refine ⟨h.get user (by decide), fill (x := w 1) user stores mine code.2.1 text 144 8
    (by simp [Avoid]) (by decide) (fun _ => Scan.read_eight _ _ _) fun m12 stores text => ?_⟩
  x86_block text
  simp only [zeroAdd, run.stack, arg, show readLE m12 (sp + 112) 8 = w 2 from
    cell (112, 8, _) (by field_mem) (by change 120 ≤ 224; decide) stores]
  refine ⟨h.get user (by decide), fill (x := w 2) user stores mine code.2.1 text 152 8
    (by simp [Avoid]) (by decide) (fun _ => Scan.read_eight _ _ _) fun m13 stores text => ?_⟩
  x86_block text
  rw [show build + (349#64 + (7#64 + 8629708)) = btcdAMD64Barrier by decide, off stores]
  refine ⟨user.read (quiet.1.mono fun _ h => h.1), ?_⟩
  rw [ite_eq_right (by decide)]
  x86_block text
  simp only [zeroAdd, run.stack, show readLE m13 (sp + 96) 8 = w 0 from
    cell (96, 8, _) (by field_mem) (by change 104 ≤ 224; decide) stores,
    show readLE m13 (sp + 216) 8 = r 11 from
    cell (216, 8, _) (by field_mem) (by change 224 ≤ 224; decide) stores,
    show readLE m13 (sp + 120) 8 = w 3 from
    cell (120, 8, _) (by field_mem) (by change 128 ≤ 224; decide) stores,
    show readLE m13 (sp + 128) 8 = w 4 from
    cell (128, 8, _) (by field_mem) (by change 136 ≤ 224; decide) stores]
  refine ⟨h.get user (by decide), h.get user (by decide), h.get user (by decide),
    h.get user (by decide), ?_⟩
  x86_block text
  simp only [zeroAdd, arg]
  refine fill (x := w 0) user stores mine code.2.1 text 136 8
    (by simp [Avoid]) (by decide) (fun _ => Scan.read_eight _ _ _) fun m14 stores text => ?_
  x86_block text
  simp only [zeroAdd, arg]
  refine fill (x := r 11) user stores mine code.2.1 text 80 8
    (by simp [Avoid]) (by decide) (fun _ => Scan.read_eight _ _ _) fun m15 stores text => ?_
  x86_block text
  simp only [zeroAdd, arg]
  refine fill (x := w 3) user stores mine code.2.1 text 88 8
    (by simp [Avoid]) (by decide) (fun _ => Scan.read_eight _ _ _) fun m16 stores text => ?_
  x86_block text
  simp only [zeroAdd, run.stack, arg, show readLE m16 (sp + 136) 8 = w 5 from
    cell (136, 8, _) (by field_mem) (by change 144 ≤ 224; decide) stores]
  refine ⟨h.get user (by decide), fill (x := w 5) user stores mine code.2.1 text 120 8
    (by simp [Avoid]) (by decide) (fun _ => Scan.read_eight _ _ _) fun m17 stores text => ?_⟩
  x86_block text
  simp only [zeroAdd, run.stack, arg, show readLE m17 (sp + 144) 8 = w 6 from
    cell (144, 8, _) (by field_mem) (by change 152 ≤ 224; decide) stores]
  refine ⟨h.get user (by decide), fill (x := w 6) user stores mine code.2.1 text 128 8
    (by simp [Avoid]) (by decide) (fun _ => Scan.read_eight _ _ _) fun m18 stores text => ?_⟩
  x86_block text
  simp only [zeroAdd, arg]
  refine fill (x := w 4) user stores mine code.2.1 text 112 8
    (by simp [Avoid]) (by decide) (fun _ => Scan.read_eight _ _ _) fun m19 stores text => ?_
  have back : readLE m19 (sp + 88) 8 = link :=
    cell (88, 8, link) (by field_mem) (by change 96 ≤ 224; decide) stores
  x86_block text
  simp only [run.stack, arg]
  exact ⟨h.get user (q := 80) (by decide), h.get user (q := 88) (by decide),
    by erw [back]; exact canonical, ⟨back, rfl, run.thread, run.low, run.high⟩, trivial, stores⟩

end BtcLean.Impl.ISA.X86.Taproot
