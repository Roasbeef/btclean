import BtcLean.Impl.ISA.RV64.FrameBeside
import BtcLean.Impl.ISA.RV64.ReadyCall
import BtcLean.Impl.ISA.RV64.TaprootAnnexOption
import BtcLean.Impl.ISA.RV64.TaprootEntry
import BtcLean.Impl.ISA.TapscriptRecord

/-!
  # The btcd tapscript signature check on RV64 up to its options

  verifyTapscript always passes the option for the BIP342 extension. The closure
  of this option points into the context of the script path. With an annex the
  method also makes the closure of the annex option.

  Checked claims:
  * The first closure holds the leaf hash and the code separator position of the
    context.
  * The method continues with the annex exactly if the context has one.
-/

namespace BtcLean.Impl.ISA.RV64.Taproot

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Segwit (Fields Holds Avoid)
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.Sighash (ScriptPathExtension)

set_option maxRecDepth 32768

/-- The address of verifyTapscript. -/
abbrev script : Word := btcdRV64VerifyTapscriptBase

/-- The code of verifyTapscript. -/
abbrev scriptText : Word × Array (BitVec 8) := (script, btcdRV64VerifyTapscript)

/-- The parts of the stack that the method may change. -/
def scriptArea : List (Nat × Nat) := [(0, 264), (272, 8)]

/-- The words that the method saves at its entry. -/
abbrev holding (link r : Word) : Fields := [(272, 8, r), (0, 8, link)]

variable {p : Permissions} {lib : Library} {H : GoHeap} {S sp g r link o x pos ptr len cap : Word}
  {D depth cost : Nat} {I : Word → Prop} {start first m : Memory} {s : State} {l : Fields}
  {annex : Option (List UInt8)} {ext : ScriptPathExtension}

/-- The state of the method at one program counter. -/
abbrev InScript := ReadyIn 280 scriptArea

/-- The method can load the context through the engine. -/
theorem context_loads (f : GoFrame p H ⟨sp, depth, 280⟩ g I start m)
    (leaf : RecordLeaf (fun x => p.readable x ∧ I x) start r annex ext) :
    DataAccess p.readable (r + 280) 8 ∧ DataAccess p.readable (readLE m (r + 280) 8 + 424) 8 ∧
      readLE m (readLE m (r + 280) 8 + 424) 8 = contextAt start r := by
  have a := field leaf.1 leaf.2.1 280 8 (by decide) (.inr rfl) rfl
  have vm : readLE m (r + 280) 8 = readLE start (r + 280) 8 := f.read a.2
  have engine := leaf.2.2.1
  have align := leaf.2.2.2.1
  refine ⟨a.1, ?_⟩
  rw [vm]
  refine ⟨⟨?_, engine.mono fun _ h => h.1⟩, f.read (engine.mono fun _ h => h.2)⟩
  rw [BitVec.toNat_add]
  change (_ + 424) % 2 ^ 64 % 8 = 0
  omega

/-- The words that the method keeps during the first allocation. -/
abbrev positioned (link r x pos : Word) : Fields := (92, 4, pos) :: (120, 8, x) :: holding link r

/-- The prologue saves the context and asks for the first closure. -/
theorem scriptEnter (code : Linked p I start scriptText)
    (h : GoLocals writerAssert p H ⟨S, D, 16⟩ g I start start [(8, 8)] [] 0 s.mem)
    (deep : 368 ≤ D) (pc : s.pc = script) (stack : s.regs 2 = S) (thread : s.regs 27 = g)
    (ret : s.regs 1 = link) (arg : s.regs 10 = r)
    (leaf : RecordLeaf (fun x => p.readable x ∧ I x) start r annex ext) :
    CheckedArrives p s fun u =>
      InScript p H (S - word 264) g (D - 264) I start start btcdRV64NewObjectTrampolineBase
        (positioned link r (contextAt start r)
          (ext.codeSeparatorPosition.toBitVec.zeroExtend 64)) 0 u ∧
        u.regs 1 = script + 64 ∧ u.regs 10 = GoType.version.base := by
  refine from_pc pc ?_
  have frame := h.frame
  have text := code.now frame
  have ex := code.1
  have bound := frame.bound
  have guard := frame.guard
  dsimp only at bound text ex
  have seat : GoLocals writerAssert p H ⟨S - word 264, D - 264, 280⟩ g I start start scriptArea []
      0 s.mem := h.deeper (k := 264) (by dsimp only; omega) rfl
  have base : S + -264 = S - word 264 := (BitVec.sub_eq_add_neg _ _).symm
  have below : (S + -136).toNat = S.toNat - 136 := by
    rw [show S + -136 = S - word 136 from (BitVec.sub_eq_add_neg _ _).symm]
    exact StackArea.below_nat (by omega)
  have x : LeafContext _ start (contextAt start r) annex ext := leaf.2.2.2.2
  rv_window text ex
  simp only [stack, thread]
  rw [show readLE s.mem (g + 16) 8 = _ from frame.read guard.2.2]
  refine ⟨⟨guard.1, guard.2.1⟩, ?_⟩
  rw [ite_eq_left (by rw [decide_eq_true_iff, below]; omega)]
  rv_window text ex
  simp only [stack, ret, base]
  refine linkPut seat code (List.forall_mem_nil _) (by decide) (by decide)
    fun m0 seat text => ?_
  rv_window text ex
  simp only [stack, ret, base]
  refine linkPut (seat.forget (List.forall_mem_nil _)) code (List.forall_mem_nil _) (by decide)
    (by decide) fun m1 seat text => ?_
  rv_window text ex
  simp only [arg]
  refine put seat code 272 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m2 seat text => ?_
  have loads := context_loads seat.frame leaf
  have pos := field x.span x.aligned 24 4 (by decide) (.inl rfl) rfl
  rv_window text ex
  simp only [arg, loads.2.2]
  refine ⟨loads.1, loads.2.1, put seat code 120 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m3 seat text => ?_⟩
  rv_window text ex
  simp only [show readLE m3 (contextAt start r + 24) 4 = _ from
    (seat.frame.read pos.2).trans x.position]
  refine ⟨pos.1, put (x := ext.codeSeparatorPosition.toBitVec.zeroExtend 64) seat code 92 4
    (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => (slot_four _ _ _).trans (by bv_decide)) fun m4 seat text => ?_⟩
  rv_window text ex
  exact ⟨_, .refl, ⟨by dsimp only; decide, rfl, thread, seat⟩, by change _ + _ = _; decide,
    by change _ + _ = _; decide⟩

/-- The fields of the closure for the extension. -/
abbrev extending (x pos : Word) : Fields :=
  [(32, 4, pos), (8, 8, x + 28), (24, 8, 32), (16, 8, 32),
    (0, 8, btcdRV64ScriptPathWithVersionBase)]

/-- The method fills the first closure and tests the annex. -/
theorem scriptVersion (code : Linked p I start scriptText)
    (h : InScript p H sp g depth I start start (script + 64)
      (positioned link r (contextAt start r) (ext.codeSeparatorPosition.toBitVec.zeroExtend 64))
      cost s) (arg : s.regs 10 = o)
    (own : GoLocals.Fresh p H ⟨sp, depth, 280⟩ I start s.mem [(o, 40)]) (align : o.toNat % 8 = 0)
    (quiet : Quiet p I start)
    (leaf : RecordLeaf (fun x => p.readable x ∧ I x) start r annex ext) :
    CheckedArrives p s fun u =>
      InScript p H sp g depth I start start (if readLE start (contextAt start r) 8 = 0
          then script + 262 else script + 170)
        ((128, 8, o) :: holding link r) cost u ∧
        Holds u.mem o (extending (contextAt start r)
          (ext.codeSeparatorPosition.toBitVec.zeroExtend 64)) ∧ H.Grown 0 s.mem u.mem ∧
        (readLE start (contextAt start r) 8 = 0 →
          u.regs 5 = r ∧ u.regs 6 = 1 ∧ u.regs 17 = sp + 128) ∧
        (readLE start (contextAt start r) 8 ≠ 0 →
          u.regs 6 = contextAt start r ∧ u.regs 7 = readLE start (contextAt start r) 8) := by
  refine from_pc h.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  have mine := (own _ (.head _)).1
  have x : LeafContext _ start (contextAt start r) annex ext := leaf.2.2.2.2
  obtain ⟨pos, known⟩ : ∃ pos, pos = BitVec.zeroExtend 64 ext.codeSeparatorPosition.toBitVec :=
    ⟨_, rfl⟩
  rw [← known] at h ⊢
  have fill : Filled o 40 s.mem [] s.mem :=
    ⟨.refl, List.forall_mem_nil _, List.forall_mem_nil _⟩
  have cell (f : Nat × Nat × Word) (mem : f ∈ positioned link r (contextAt start r) pos)
      (inner : f.1 + f.2.1 ≤ 280) {m : Memory} {fs : Fields} (fill : Filled o 40 s.mem fs m) :
      readLE m (sp + word f.1) f.2.1 = f.2.2 :=
    (fill.writes.read (.single (mine.frame h.locals.frame inner).flip)).trans (h.know f mem)
  rv_window text ex
  simp only [arg]
  refine fill.putBase (x := btcdRV64ScriptPathWithVersionBase) mine align code.2.1 text 8
    (by decide) (List.forall_mem_nil _) (by decide) (fun q => (Scan.read_eight _ _ _).trans
      (by change _ + _ = _; decide)) fun m0 fill text => ?_
  rv_window text ex
  simp only [arg]
  refine fill.put (x := 32) mine align code.2.1 text 16 8 (by decide)
    (by simp [Avoid]) (by decide) (fun _ => Scan.read_eight _ _ _) fun m1 fill text => ?_
  rv_window text ex
  simp only [arg]
  refine fill.put (x := 32) mine align code.2.1 text 24 8 (by decide)
    (by simp [Avoid]) (by decide) (fun _ => Scan.read_eight _ _ _) fun m2 fill text => ?_
  have off : readLE m2 btcdRV64Barrier 4 = 0 :=
    (fill.writes.read (mine.spare (quiet.1.mono fun _ h => h.2))).trans
      ((h.locals.frame.read (quiet.1.mono fun _ h => h.2)).trans quiet.2)
  rv_window text ex
  rw [show script + (8155224#64 + -1632) = btcdRV64Barrier by decide, off]
  simp only [h.stack, show readLE m2 (sp + 120) 8 = contextAt start r from
    cell (120, 8, contextAt start r) (by field_mem) (by change 128 ≤ 280; decide) fill]
  refine ⟨⟨by decide, quiet.1.mono fun _ h => h.1⟩, h.get (by decide), ?_⟩
  rw [ite_eq_left (by decide)]
  rv_window text ex
  simp only [arg]
  refine fill.put (x := contextAt start r + 28) mine align code.2.1 text 8 8 (by decide)
    (by simp [Avoid]) (by decide) (fun _ => Scan.read_eight _ _ _) fun m3 fill text => ?_
  rv_window text ex
  simp only [h.stack, arg, show readLE m3 (sp + 92) 4 = pos from
    cell (92, 4, pos) (by field_mem) (by change 96 ≤ 280; decide) fill]
  refine ⟨h.get (by decide), fill.put (x := pos) mine align code.2.1 text 32 4 (by decide)
    (by simp [Avoid]) (by decide) (fun _ => (slot_four _ _ _).trans
      (by rw [known]; bv_decide)) fun m4 fill text => ?_⟩
  have seat := h.locals.object own fill.writes
  have live : H.Grown 0 s.mem m4 :=
    (mine.own (C := writerAssert) (rs := [(o, 40)]) (.head _) fill.writes).grown
  have seat := seat.forget (l' := holding link r) fun f mem => .tail _ (.tail _ mem)
  have holds := fill.holds
  have within := fill.inside
  rv_window text ex
  simp only [h.stack]
  refine putBeside seat mine live holds within code 128 (of_decide_eq_true rfl)
    (by decide) (by decide) fun m5 seat live holds text => ?_
  rv_window text ex
  refine putBeside (seat.forget fun _ => .tail _) mine live holds within code
    136 (of_decide_eq_true rfl) (by decide) (by decide) fun m6 seat live holds text => ?_
  rv_window text ex
  refine putBeside (seat.forget fun _ => .tail _) mine live holds within code
    144 (of_decide_eq_true rfl) (by decide) (by decide) fun m7 seat live holds text => ?_
  rv_window text ex
  refine putBeside (seat.forget fun _ => .tail _) mine live holds within code
    152 (of_decide_eq_true rfl) (by decide) (by decide) fun m8 seat live holds text => ?_
  rv_window text ex
  simp only [h.stack, arg]
  refine putBeside (seat.forget fun _ => .tail _) mine live holds within code
    128 (of_decide_eq_true rfl) (by decide) (by decide) fun m9 seat live holds text => ?_
  have loads := context_loads seat.frame leaf
  have head := field x.span x.aligned 0 8 (by decide) (.inr rfl) rfl
  rw [show contextAt start r + word 0 = contextAt start r from BitVec.add_zero _] at head
  rv_window text ex
  simp only [h.stack, show readLE m9 (sp + 272) 8 = r from
    seat.holds (272, 8, r) (by field_mem), loads.2.2, seat.frame.read head.2]
  refine ⟨h.get (by decide), loads.1, loads.2.1, head.1, ?_⟩
  by_cases none : readLE start (contextAt start r) 8 = 0
  · rw [ite_eq_right (by simpa using none), ite_eq_left none]
    rv_window text ex
    exact ⟨_, .refl, ⟨by dsimp only; decide, h.stack, h.thread, seat⟩, holds, live,
      fun _ => ⟨rfl, rfl, rfl⟩, fun no => absurd none no⟩
  rw [ite_eq_left (by simpa using none), ite_eq_right none]
  exact ⟨_, .refl, ⟨by dsimp only; decide, h.stack, h.thread, seat⟩, holds, live,
    fun no => absurd no none, fun _ => ⟨rfl, rfl⟩⟩

end BtcLean.Impl.ISA.RV64.Taproot
