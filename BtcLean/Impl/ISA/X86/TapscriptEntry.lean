import BtcLean.Impl.ISA.TapscriptRecord
import BtcLean.Impl.ISA.X86.FrameBeside
import BtcLean.Impl.ISA.X86.ReadyCall
import BtcLean.Impl.ISA.X86.TaprootAnnexOption
import BtcLean.Impl.ISA.X86.TaprootEntry

/-!
  # The btcd tapscript signature check on x86-64 up to its options

  verifyTapscript always passes the option for the BIP342 extension. The closure
  of this option points into the context of the script path. With an annex the
  method also makes the closure of the annex option.

  Checked claims:
  * The first closure holds the leaf hash and the code separator position of the
    context.
  * The method continues with the annex exactly if the context has one.
-/

namespace BtcLean.Impl.ISA.X86.Taproot

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Segwit (Fields Holds Avoid)
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.Sighash (ScriptPathExtension)

set_option maxRecDepth 32768

/-- The address of verifyTapscript. -/
abbrev script : Word := btcdAMD64VerifyTapscriptBase

/-- The code of verifyTapscript. -/
abbrev scriptText : Word × Array (BitVec 8) := (script, btcdAMD64VerifyTapscript)

/-- The parts of the stack that the method may change. -/
def scriptArea : List (Nat × Nat) := [(0, 272), (272, 8)]

/-- The words that the method saves at its entry. -/
abbrev scriptHolding (link r : Word) : Fields := [(272, 8, r), (264, 8, link)]

variable {p : Permissions} {lib : Library} {H : GoHeap} {S sp g r link o x pos ptr len cap : Word}
  {D depth cost : Nat} {I : Word → Prop} {start first m : Memory} {s : State} {l : Fields}
  {annex : Option (List UInt8)} {ext : ScriptPathExtension}

/-- The state of the method with one control state. -/
abbrev InScript := ReadyIn 280 scriptArea

/-- The method can load the context through the engine. -/
theorem context_loads (user : Canonical p) (f : GoFrame p H ⟨sp, depth, 280⟩ g I start m)
    (leaf : RecordLeaf (fun x => p.readable x ∧ I x) start r annex ext) :
    UserSpan p.readable (r + 280) 8 ∧ UserSpan p.readable (readLE m (r + 280) 8 + 424) 8 ∧
      readLE m (readLE m (r + 280) 8 + 424) 8 = contextAt start r := by
  have a := field user leaf.1 280 8 (by decide)
  have vm : readLE m (r + 280) 8 = readLE start (r + 280) 8 := f.read a.2
  have engine := leaf.2.2.1
  refine ⟨a.1, ?_⟩
  rw [vm]
  exact ⟨user.read (engine.mono fun _ h => h.1), f.read (engine.mono fun _ h => h.2)⟩

/-- The words that the method keeps during the first allocation. -/
abbrev positioned (link r x pos : Word) : Fields := (84, 4, pos) ::
  (112, 8, x) :: scriptHolding link r

/-- The prologue saves the context and asks for the first closure. -/
theorem scriptEnter (user : Canonical p) (code : Linked p I start scriptText)
    (h : GoLocals writerAssert p H ⟨S, D, 8⟩ g I start start [(0, 8)] [] 0 s.mem)
    (deep : 280 ≤ D) (call : Calls script link S g s) (arg : s.regs 0 = r)
    (leaf : RecordLeaf (fun x => p.readable x ∧ I x) start r annex ext) :
    CheckedArrives p s fun u =>
      InScript p H (S - word 272) g (D - 272) I start start
        (Calls btcdAMD64NewObjectBase (script + 75) (S - word 272) g)
        (positioned link r (contextAt start r)
          (ext.codeSeparatorPosition.toBitVec.zeroExtend 64)) 0 u ∧
        u.regs 0 = GoType.version.base := by
  have run := call.run
  refine from_pc run.pc ?_
  have frame := h.frame
  have text := code.now frame
  have ex := code.1
  have bound := frame.bound
  have guard := frame.guard
  dsimp only at bound text ex
  have less : (S - 8 + -136).toNat = S.toNat - 144 := by
    rw [show S - 8 + -136 = S - word 144 by simp only [word]; bv_decide]
    exact StackArea.below_nat (by omega)
  have bp : S - 8 - 8 = S - word 272 + word 256 := by simp only [word]; bv_decide
  have base : S - word 272 + word 256 - 256 = S - word 272 := by simp only [word]; bv_decide
  have low : GoLocals writerAssert p H ⟨S - word 272, D - 272, 280⟩ g I start start scriptArea
      [(264, 8, link)] 0 s.mem := opened call h 272 (by omega) rfl
  have x : LeafContext _ start (contextAt start r) annex ext := leaf.2.2.2.2
  x86_block text
  simp only [zeroAdd, run.stack, run.thread]
  rw [show readLE s.mem (g + 16) 8 = _ from frame.read guard.2.2]
  refine ⟨user.read guard.2.1, ?_⟩
  erw [ite_eq_right (Execute.above (by rw [less]; omega))]
  x86_block text
  simp only [run.stack, bp]
  refine put user low code 256 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m1 seat text => ?_
  have seat := seat.forget (l' := [(264, 8, link)]) fun _ => .tail _
  x86_block text
  simp only [zeroAdd, base, arg]
  refine put user seat code 272 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m2 seat text => ?_
  have loads := context_loads user seat.frame leaf
  have pos := field user x.span 24 4 (by decide)
  x86_block text
  simp only [zeroAdd, arg, loads.2.2]
  refine ⟨loads.1, loads.2.1, put user seat code 112 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m3 seat text => ?_⟩
  x86_block text
  simp only [zeroAdd, show readLE m3 (contextAt start r + 24) 4 = _ from
    (seat.frame.read pos.2).trans x.position]
  refine ⟨pos.1, put (x := ext.codeSeparatorPosition.toBitVec.zeroExtend 64) user seat code 84 4
    (of_decide_eq_true rfl) (by decide)
    (fun _ => (RV64.slot_four _ _ _).trans (by bv_decide)) fun m4 seat text => ?_⟩
  x86_block text
  exact ⟨below user seat.frame (by omega), by dsimp only; decide, _, .refl,
    ⟨.of (m := m4) (enters% run) (by decide),
      by exact seat.called (by omega)⟩,
    by change _ + _ = _; decide⟩

/-- The fields of the closure for the extension. -/
abbrev extending (x pos : Word) : Fields :=
  [(32, 4, pos), (8, 8, x + 28), (24, 8, 32), (16, 8, 32),
    (0, 8, btcdAMD64ScriptPathWithVersionBase)]

/-- The method fills the first closure and tests the annex. -/
theorem scriptVersion (user : Canonical p) (code : Linked p I start scriptText)
    (h : InScript p H sp g depth I start start (Runs (script + 75) sp g)
      (positioned link r (contextAt start r) (ext.codeSeparatorPosition.toBitVec.zeroExtend 64))
      cost s) (arg : s.regs 0 = o)
    (own : GoLocals.Fresh p H ⟨sp, depth, 280⟩ I start s.mem [(o, 40)]) (quiet : Quiet p I start)
    (leaf : RecordLeaf (fun x => p.readable x ∧ I x) start r annex ext) :
    CheckedArrives p s fun u =>
      InScript p H sp g depth I start start (Runs (if readLE start (contextAt start r) 8 = 0
          then script + 316 else script + 194) sp g)
        ((120, 8, o) :: scriptHolding link r) cost u ∧
        Holds u.mem o (extending (contextAt start r)
          (ext.codeSeparatorPosition.toBitVec.zeroExtend 64)) ∧ H.Grown 0 s.mem u.mem ∧
        u.regs 10 = r ∧ (readLE start (contextAt start r) 8 = 0 →
          u.regs 0 = 1 ∧ u.regs 2 = sp + 120) ∧
        (readLE start (contextAt start r) 8 ≠ 0 →
          u.regs 11 = contextAt start r ∧ u.regs 12 = readLE start (contextAt start r) 8) := by
  have run := h.run
  refine from_pc run.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  have mine := (own _ (.head _)).1
  have x : LeafContext _ start (contextAt start r) annex ext := leaf.2.2.2.2
  obtain ⟨pos, known⟩ : ∃ pos, pos = BitVec.zeroExtend 64 ext.codeSeparatorPosition.toBitVec :=
    ⟨_, rfl⟩
  rw [← known] at h ⊢
  have stores : Filled o 40 s.mem [] s.mem :=
    ⟨.refl, List.forall_mem_nil _, List.forall_mem_nil _⟩
  have cell (f : Nat × Nat × Word) (mem : f ∈ positioned link r (contextAt start r) pos)
      (inner : f.1 + f.2.1 ≤ 280) {m : Memory} {fs : Fields} (fill : Filled o 40 s.mem fs m) :
      readLE m (sp + word f.1) f.2.1 = f.2.2 :=
    (fill.writes.read (.single (mine.frame h.locals.frame inner).flip)).trans (h.know f mem)
  x86_block text
  simp only [zeroAdd, addZero, arg]
  refine fillBase (x := btcdAMD64ScriptPathWithVersionBase) user stores mine code.2.1 text 8
    (List.forall_mem_nil _) (by decide) (fun q => (Scan.read_eight _ _ _).trans
      (by change _ + _ = _; decide)) fun m0 stores text => ?_
  x86_block text
  simp only [zeroAdd, arg]
  refine fill (x := 32) user stores mine code.2.1 text 16 8
    (by simp [Avoid]) (by decide) (fun _ => Scan.read_eight _ _ _) fun m1 stores text => ?_
  x86_block text
  simp only [zeroAdd, arg]
  refine fill (x := 32) user stores mine code.2.1 text 24 8
    (by simp [Avoid]) (by decide) (fun _ => Scan.read_eight _ _ _) fun m2 stores text => ?_
  have off : readLE m2 btcdAMD64Barrier 4 = 0 :=
    (stores.writes.read (mine.spare (quiet.1.mono fun _ h => h.2))).trans
      ((h.locals.frame.read (quiet.1.mono fun _ h => h.2)).trans quiet.2)
  x86_block text
  simp only [zeroAdd, run.stack, show readLE m2 (sp + 112) 8 = contextAt start r from
    cell (112, 8, contextAt start r) (by field_mem) (by change 120 ≤ 280; decide) stores]
  rw [show script + (101#64 + (5#64 + (4#64 + (7#64 + 8627931)))) = btcdAMD64Barrier by decide, off]
  refine ⟨h.get user (by decide), user.read (quiet.1.mono fun _ h => h.1), ?_⟩
  rw [ite_eq_left (by decide)]
  x86_block text
  simp only [zeroAdd, arg]
  refine fill (x := contextAt start r + 28) user stores mine code.2.1 text 8 8 (by simp [Avoid])
    (by decide) (fun _ => Scan.read_eight _ _ _) fun m3 stores text => ?_
  x86_block text
  simp only [zeroAdd, run.stack, arg, show readLE m3 (sp + 84) 4 = pos from
    cell (84, 4, pos) (by field_mem) (by change 88 ≤ 280; decide) stores]
  refine ⟨h.get user (by decide), fill (x := pos) user stores mine code.2.1 text 32 4
    (by simp [Avoid]) (by decide) (fun _ => (RV64.slot_four _ _ _).trans
      (by rw [known]; bv_decide)) fun m4 stores text => ?_⟩
  have seat := h.locals.object own stores.writes
  have live : H.Grown 0 s.mem m4 :=
    (mine.own (C := writerAssert) (rs := [(o, 40)]) (.head _) stores.writes).grown
  have seat := seat.forget (l' := scriptHolding link r) fun f mem => .tail _ (.tail _ mem)
  have holds := stores.holds
  have within := stores.inside
  x86_block text
  simp only [zeroAdd, addZero, run.stack]
  refine pairBeside user seat mine live holds within code 120 (of_decide_eq_true rfl)
    (by decide) fun m5 seat live holds text => ?_
  x86_block text
  simp only [zeroAdd]
  refine pairBeside user seat mine live holds within code 136 (of_decide_eq_true rfl)
    (by decide) fun m6 seat live holds text => ?_
  x86_block text
  simp only [zeroAdd, run.stack, arg]
  refine putBeside user seat mine live holds within code 120 (of_decide_eq_true rfl)
    (by decide) fun m7 seat live holds text => ?_
  have loads := context_loads user seat.frame leaf
  have head := field user x.span 0 8 (by decide)
  rw [show contextAt start r + word 0 = contextAt start r from BitVec.add_zero _] at head
  x86_block text
  simp only [zeroAdd, addZero, run.stack, show readLE m7 (sp + 272) 8 = r from
    seat.holds (272, 8, r) (by field_mem), loads.2.2, seat.frame.read head.2]
  refine ⟨h.get user (by decide), loads.1, loads.2.1, head.1, ?_⟩
  by_cases none : readLE start (contextAt start r) 8 = 0
  · rw [ite_eq_right (by simpa using none), ite_eq_left none]
    x86_block text
    exact ⟨by dsimp only; decide, _, .refl,
      ⟨⟨by dsimp only; decide, run.stack, run.thread, run.low, run.high⟩, seat⟩, holds, live, rfl,
        fun _ => ⟨rfl, rfl⟩, fun no => absurd none no⟩
  rw [ite_eq_left (by simpa using none), ite_eq_right none]
  exact ⟨by dsimp only; decide, _, .refl,
    ⟨⟨by dsimp only; decide, run.stack, run.thread, run.low, run.high⟩, seat⟩, holds, live, rfl,
      fun no => absurd no none, fun _ => ⟨rfl, rfl⟩⟩

end BtcLean.Impl.ISA.X86.Taproot
