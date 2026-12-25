import BtcLean.Impl.ISA.X86.TapscriptEntry

/-!
  # The annex of the btcd tapscript signature check on x86-64

  If the context of the script path has an annex, verifyTapscript makes a second
  closure and stores it behind the first one in the table of options.

  Checked claims:
  * The second closure holds the slice of the annex.
  * The table has two entries after this step.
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

variable {p : Permissions} {H : GoHeap} {sp g r link o o' x ptr len cap : Word}
  {depth cost : Nat} {I : Word → Prop} {start first : Memory} {s : State}
  {annex : Option (List UInt8)} {ext : ScriptPathExtension}

/-- The words that the method keeps during the second allocation. -/
abbrev slicing (link r o ptr len cap : Word) : Fields :=
  (88, 8, cap) :: (96, 8, len) :: (104, 8, ptr) :: (120, 8, o) :: scriptHolding link r

/-- The method saves the slice of the annex and asks for the second closure. -/
theorem scriptAsk (user : Canonical p) (code : Linked p I start scriptText)
    (h : InScript p H sp g depth I start first (Runs (script + 194) sp g)
      ((120, 8, o) :: scriptHolding link r) cost s) (deep : 8 ≤ depth) (at_ : s.regs 11 = x)
    (ptr : s.regs 12 = readLE start x 8)
    (leaf : LeafContext (fun x => p.readable x ∧ I x) start x annex ext) :
    CheckedArrives p s fun u =>
      InScript p H sp g depth I start first (Calls btcdAMD64NewObjectBase (script + 229) sp g)
        (slicing link r o (readLE start x 8) (readLE start (x + 8) 8) (readLE start (x + 16) 8))
        cost u ∧ u.regs 0 = GoType.annex.base := by
  have run := h.run
  refine from_pc run.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  have f1 := field user leaf.span 8 8 (by decide)
  have f2 := field user leaf.span 16 8 (by decide)
  x86_block text
  simp only [zeroAdd, run.stack, ptr]
  refine put user h.locals code 104 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m0 seat text => ?_
  x86_block text
  simp only [zeroAdd, run.stack, at_, show readLE m0 (x + 8) 8 = _ from seat.frame.read f1.2]
  refine ⟨f1.1, put user seat code 96 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m1 seat text => ?_⟩
  x86_block text
  simp only [zeroAdd, run.stack, at_, show readLE m1 (x + 16) 8 = _ from seat.frame.read f2.2]
  refine ⟨f2.1, put user seat code 88 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m2 seat text => ?_⟩
  x86_block text
  simp only [run.stack]
  exact ⟨below user seat.frame deep, by dsimp only; decide, _, .refl,
    ⟨.of (m := m2) (enters% run) (by decide), by exact seat.called deep⟩,
    by change _ + _ = _; decide⟩

/-- The fields of the closure for the annex. -/
abbrev annexing (ptr len cap : Word) : Fields :=
  [(8, 8, ptr), (24, 8, cap), (16, 8, len), (0, 8, btcdAMD64ScriptPathWithAnnexBase)]

/-- The method fills the second closure and puts it in the table. -/
theorem scriptAnnex (user : Canonical p) (code : Linked p I start scriptText)
    (h : InScript p H sp g depth I start first (Runs (script + 229) sp g)
      (slicing link r o ptr len cap) cost s) (arg : s.regs 0 = o')
    (own : GoLocals.Fresh p H ⟨sp, depth, 280⟩ I first s.mem [(o', 32)]) (quiet : Quiet p I start) :
    CheckedArrives p s fun u =>
      InScript p H sp g depth I start first (Runs (script + 316) sp g)
        ((128, 8, o') :: (120, 8, o) :: scriptHolding link r) cost u ∧
        Holds u.mem o' (annexing ptr len cap) ∧ H.Grown 0 s.mem u.mem ∧
        u.regs 10 = r ∧ u.regs 0 = 2 ∧ u.regs 2 = sp + 120 := by
  have run := h.run
  refine from_pc run.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  have mine := (own _ (.head _)).1
  have stores : Filled o' 32 s.mem [] s.mem :=
    ⟨.refl, List.forall_mem_nil _, List.forall_mem_nil _⟩
  have cell (f : Nat × Nat × Word) (mem : f ∈ slicing link r o ptr len cap)
      (inner : f.1 + f.2.1 ≤ 280) {m : Memory} {fs : Fields} (fill : Filled o' 32 s.mem fs m) :
      readLE m (sp + word f.1) f.2.1 = f.2.2 :=
    (fill.writes.read (.single (mine.frame h.locals.frame inner).flip)).trans (h.know f mem)
  x86_block text
  simp only [zeroAdd, addZero, arg]
  refine fillBase (x := btcdAMD64ScriptPathWithAnnexBase) user stores mine code.2.1 text 8
    (List.forall_mem_nil _) (by decide) (fun q => (Scan.read_eight _ _ _).trans
      (by change _ + _ = _; decide)) fun m0 stores text => ?_
  x86_block text
  simp only [zeroAdd, run.stack, arg, show readLE m0 (sp + 96) 8 = len from
    cell (96, 8, len) (by field_mem) (by change 104 ≤ 280; decide) stores]
  refine ⟨h.get user (by decide), fill (x := len) user stores mine code.2.1 text 16 8
    (by simp [Avoid]) (by decide) (fun _ => Scan.read_eight _ _ _) fun m1 stores text => ?_⟩
  x86_block text
  simp only [zeroAdd, run.stack, arg, show readLE m1 (sp + 88) 8 = cap from
    cell (88, 8, cap) (by field_mem) (by change 96 ≤ 280; decide) stores]
  refine ⟨h.get user (by decide), fill (x := cap) user stores mine code.2.1 text 24 8
    (by simp [Avoid]) (by decide) (fun _ => Scan.read_eight _ _ _) fun m2 stores text => ?_⟩
  have off : readLE m2 btcdAMD64Barrier 4 = 0 :=
    (stores.writes.read (mine.spare (quiet.1.mono fun _ h => h.2))).trans
      ((h.locals.frame.read (quiet.1.mono fun _ h => h.2)).trans quiet.2)
  x86_block text
  rw [show script + (257#64 + (7#64 + 8627784)) = btcdAMD64Barrier by decide, off]
  refine ⟨user.read (quiet.1.mono fun _ h => h.1), ?_⟩
  rw [ite_eq_right (by decide)]
  x86_block text
  simp only [zeroAdd, run.stack, show readLE m2 (sp + 104) 8 = ptr from
    cell (104, 8, ptr) (by field_mem) (by change 112 ≤ 280; decide) stores]
  refine ⟨h.get user (by decide), ?_⟩
  x86_block text
  simp only [zeroAdd, arg]
  refine fill (x := ptr) user stores mine code.2.1 text 8 8 (by simp [Avoid]) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m3 stores text => ?_
  have seat := h.locals.object own stores.writes
  have live : H.Grown 0 s.mem m3 :=
    (mine.own (C := writerAssert) (rs := [(o', 32)]) (.head _) stores.writes).grown
  have seat := seat.forget (l' := (120, 8, o) :: scriptHolding link r) fun f mem =>
    .tail _ (.tail _ (.tail _ mem))
  have holds := stores.holds
  have within := stores.inside
  x86_block text
  simp only [zeroAdd, run.stack, arg]
  refine putBeside user seat mine live holds within code 128 (of_decide_eq_true rfl)
    (by decide) fun m4 seat live holds text => ?_
  x86_block text 316
  simp only [zeroAdd, run.stack, show readLE m4 (sp + 272) 8 = r from
    seat.holds (272, 8, r) (by field_mem)]
  exact ⟨h.get user (by decide), by dsimp only; decide, _, .refl,
    ⟨⟨by dsimp only; decide, run.stack, run.thread, run.low, run.high⟩, seat⟩, holds, live, rfl,
      rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Taproot
