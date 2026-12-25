import BtcLean.Impl.ISA.RV64.JoinWindow
import BtcLean.Impl.ISA.RV64.TapscriptEntry

/-!
  # The annex of the btcd tapscript signature check on RV64

  If the context of the script path has an annex, verifyTapscript makes a second
  closure and stores it behind the first one in the table of options.

  Checked claims:
  * The second closure holds the slice of the annex.
  * The table has two entries after this step.
-/

namespace BtcLean.Impl.ISA.RV64.Taproot

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Segwit (Fields Holds Avoid)
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.Sighash (ScriptPathExtension)

set_option maxRecDepth 32768

variable {p : Permissions} {H : GoHeap} {sp g r link o o' x ptr len cap : Word}
  {depth cost : Nat} {I : Word → Prop} {start first : Memory} {s : State}
  {annex : Option (List UInt8)} {ext : ScriptPathExtension}

/-- The words that the method keeps during the second allocation. -/
abbrev slicing (link r o ptr len cap : Word) : Fields :=
  (96, 8, cap) :: (104, 8, len) :: (112, 8, ptr) :: (128, 8, o) :: holding link r

/-- The method saves the slice of the annex and asks for the second closure. -/
theorem scriptAsk (code : Linked p I start scriptText)
    (h : InScript p H sp g depth I start first (script + 170) ((128, 8, o) :: holding link r) cost
      s) (at_ : s.regs 6 = x) (ptr : s.regs 7 = readLE start x 8)
    (leaf : LeafContext (fun x => p.readable x ∧ I x) start x annex ext) :
    CheckedArrives p s fun u =>
      InScript p H sp g depth I start first btcdRV64NewObjectTrampolineBase
        (slicing link r o (readLE start x 8) (readLE start (x + 8) 8) (readLE start (x + 16) 8))
        cost u ∧ u.regs 1 = script + 196 ∧ u.regs 10 = GoType.annex.base := by
  refine from_pc h.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  have f1 := field leaf.span leaf.aligned 8 8 (by decide) (.inr rfl) rfl
  have f2 := field leaf.span leaf.aligned 16 8 (by decide) (.inr rfl) rfl
  rv_window text ex
  simp only [h.stack, ptr]
  refine put h.locals code 112 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m0 seat text => ?_
  rv_window text ex
  simp only [h.stack, at_, show readLE m0 (x + 8) 8 = _ from seat.frame.read f1.2]
  refine ⟨f1.1, put seat code 104 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m1 seat text => ?_⟩
  rv_window text ex
  simp only [h.stack, at_, show readLE m1 (x + 16) 8 = _ from seat.frame.read f2.2]
  refine ⟨f2.1, put seat code 96 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m2 seat text => ?_⟩
  rv_window text ex
  exact ⟨_, .refl, ⟨by dsimp only; decide, h.stack, h.thread, seat⟩, by change _ + _ = _; decide,
    by change _ + _ = _; decide⟩

/-- The fields of the closure for the annex. -/
abbrev annexing (ptr len cap : Word) : Fields :=
  [(8, 8, ptr), (24, 8, cap), (16, 8, len), (0, 8, btcdRV64ScriptPathWithAnnexBase)]

/-- The method fills the second closure and puts it in the table. -/
theorem scriptAnnex (code : Linked p I start scriptText)
    (h : InScript p H sp g depth I start first (script + 196) (slicing link r o ptr len cap) cost s)
    (arg : s.regs 10 = o') (own : GoLocals.Fresh p H ⟨sp, depth, 280⟩ I first s.mem [(o', 32)])
    (align : o'.toNat % 8 = 0) (quiet : Quiet p I start) :
    CheckedArrives p s fun u =>
      InScript p H sp g depth I start first (script + 262)
        ((136, 8, o') :: (128, 8, o) :: holding link r) cost u ∧
        Holds u.mem o' (annexing ptr len cap) ∧ H.Grown 0 s.mem u.mem ∧
        u.regs 5 = r ∧ u.regs 6 = 2 ∧ u.regs 17 = sp + 128 := by
  refine from_pc h.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  have mine := (own _ (.head _)).1
  have fill : Filled o' 32 s.mem [] s.mem :=
    ⟨.refl, List.forall_mem_nil _, List.forall_mem_nil _⟩
  have cell (f : Nat × Nat × Word) (mem : f ∈ slicing link r o ptr len cap)
      (inner : f.1 + f.2.1 ≤ 280) {m : Memory} {fs : Fields} (fill : Filled o' 32 s.mem fs m) :
      readLE m (sp + word f.1) f.2.1 = f.2.2 :=
    (fill.writes.read (.single (mine.frame h.locals.frame inner).flip)).trans (h.know f mem)
  rv_window text ex
  simp only [arg]
  refine fill.putBase (x := btcdRV64ScriptPathWithAnnexBase) mine align code.2.1 text 8 (by decide)
    (List.forall_mem_nil _) (by decide) (fun q => (Scan.read_eight _ _ _).trans
      (by change _ + _ = _; decide)) fun m0 fill text => ?_
  rv_window text ex
  simp only [h.stack, arg, show readLE m0 (sp + 104) 8 = len from
    cell (104, 8, len) (by field_mem) (by change 112 ≤ 280; decide) fill]
  refine ⟨h.get (by decide), fill.put (x := len) mine align code.2.1 text 16 8 (by decide)
    (by simp [Avoid]) (by decide) (fun _ => Scan.read_eight _ _ _) fun m1 fill text => ?_⟩
  rv_window text ex
  simp only [h.stack, arg, show readLE m1 (sp + 96) 8 = cap from
    cell (96, 8, cap) (by field_mem) (by change 104 ≤ 280; decide) fill]
  refine ⟨h.get (by decide), fill.put (x := cap) mine align code.2.1 text 24 8 (by decide)
    (by simp [Avoid]) (by decide) (fun _ => Scan.read_eight _ _ _) fun m2 fill text => ?_⟩
  have off : readLE m2 btcdRV64Barrier 4 = 0 :=
    (fill.writes.read (mine.spare (quiet.1.mono fun _ h => h.2))).trans
      ((h.locals.frame.read (quiet.1.mono fun _ h => h.2)).trans quiet.2)
  rv_window text ex
  rw [show script + (8155356#64 + -1764) = btcdRV64Barrier by decide, off]
  refine ⟨⟨by decide, quiet.1.mono fun _ h => h.1⟩, ?_⟩
  rw [ite_eq_right (by decide)]
  rv_window text ex
  simp only [h.stack, show readLE m2 (sp + 112) 8 = ptr from
    cell (112, 8, ptr) (by field_mem) (by change 120 ≤ 280; decide) fill]
  refine ⟨h.get (by decide), ?_⟩
  rv_window text ex
  simp only [arg]
  refine fill.put (x := ptr) mine align code.2.1 text 8 8 (by decide)
    (by simp [Avoid]) (by decide) (fun _ => Scan.read_eight _ _ _) fun m3 fill text => ?_
  have seat := h.locals.object own fill.writes
  have live : H.Grown 0 s.mem m3 :=
    (mine.own (C := writerAssert) (rs := [(o', 32)]) (.head _) fill.writes).grown
  have seat := seat.forget (l' := (128, 8, o) :: holding link r) fun f mem =>
    .tail _ (.tail _ (.tail _ mem))
  have holds := fill.holds
  have within := fill.inside
  rv_window text ex
  simp only [h.stack, arg]
  refine putBeside seat mine live holds within code 136 (of_decide_eq_true rfl)
    (by decide) (by decide) fun m4 seat live holds text => ?_
  rv_until text ex 262
  simp only [h.stack, show readLE m4 (sp + 272) 8 = r from
    seat.holds (272, 8, r) (by field_mem)]
  exact ⟨h.get (by decide), _, .refl,
    ⟨by dsimp only; decide, h.stack, h.thread, seat⟩, holds, live, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.Taproot
