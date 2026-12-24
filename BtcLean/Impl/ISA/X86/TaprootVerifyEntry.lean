import BtcLean.Impl.ISA.TaprootVerifier
import BtcLean.Impl.ISA.X86.ReadyCall
import BtcLean.Impl.ISA.X86.TaprootAnnexOption
import BtcLean.Impl.ISA.X86.TaprootEntry

/-!
  # The Verify method of the btcd Taproot verifier on x86-64 up to its hash

  The method builds the option for the annex, if there is one, and calls the
  signature hash. The closure lies on the heap and the slice of options lies in
  the frame of the method.

  Checked claims:
  * The method passes the fields of its record and exactly one option for an
    annex.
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

/-- The address of the Verify method. -/
abbrev method : Word := btcdAMD64TaprootSigVerifierVerifyBase

/-- The parts of the stack that the method may change. -/
def methodArea : List (Nat × Nat) := [(0, 256), (256, 8)]

/-- The words that the method saves at its entry. -/
abbrev kept (link c : Word) : Fields := [(256, 8, c), (248, 8, link)]

variable {p : Permissions} {lib : Library} {H : GoHeap} {S sp g c link o ptr len cap w w' : Word}
  {D depth cost top k : Nat} {I : Word → Prop} {start first m : Memory} {s : State} {v : Args}
  {l : Fields} {key sig : List UInt8} {annex : Option (List UInt8)} {area : List (Nat × Nat)}
  {code : Array (BitVec 8)} {base : Word} {post : State → Prop}

/-- The state of the method with one control state. -/
abbrev InMethod := ReadyIn 264 methodArea

/-- A vector store changes two words of the frame that have no known value. -/
theorem putPair {pc fs : Word} {r : Nat → Word} {f : Flags} (user : Canonical p)
    (h : GoLocals writerAssert p H ⟨sp, depth, top⟩ g I start first area l cost m)
    (linked : Linked p I start (base, code)) (off : Nat)
    (avoid : Avoid l [(off, 8)] top ∧ Avoid l [(off + 8, 8)] top)
    (fits : Within [(off, 8)] area ∧ Within [(off + 8, 8)] area)
    (run : ∀ q, GoLocals writerAssert p H ⟨sp, depth, top⟩ g I start first area l cost q →
      Mapped base code q → CheckedArrives p ⟨pc, r, f, q, fs⟩ post)
    (inner : off + 16 ≤ top := by decide) :
    UserSpan p.writable (sp + word off) 16 ∧
      CheckedArrives p ⟨pc, r, f, storeLE 8 (storeLE 8 m (sp + word off) w)
        (sp + word (off + 8)) w', fs⟩ post := by
  have one := (h.save (w := w) off 8 avoid.1 fits.1 (by dsimp only; omega)
    (Scan.read_eight _ _ _)).forget (l' := l) fun _ => .tail _
  have two := (one.save (w := w') (off + 8) 8 avoid.2 fits.2 (by dsimp only; omega)
    (Scan.read_eight _ _ _)).forget (l' := l) fun _ => .tail _
  exact ⟨user.write (h.frame.held.high h.frame.held.write inner), run _ two (linked.now two.frame)⟩

/-- The prologue saves the record and tests the annex. -/
theorem methodEnter (user : Canonical p)
    (code : Linked p I start (method, btcdAMD64TaprootSigVerifierVerify))
    (h : GoLocals writerAssert p H ⟨S, D, 8⟩ g I start start [(0, 8)] [] 0 s.mem)
    (deep : 264 ≤ D) (call : Calls method link S g s) (arg : s.regs 0 = c)
    (record : VerifierAt (fun x => p.readable x ∧ I x) start c v key sig annex) :
    CheckedArrives p s fun u =>
      InMethod p H (S - word 256) g (D - 256) I start start
        (Runs (if readLE start (c + 112) 8 = 0 then method + 43 else method + 54)
          (S - word 256) g) (kept link c) 0 u ∧
        u.regs 2 = readLE start (c + 112) 8 ∧ u.regs 0 = c := by
  have run := call.run
  refine from_pc run.pc ?_
  have frame := h.frame
  have text := code.now frame
  have ex := code.1
  have bound := frame.bound
  have guard := frame.guard
  dsimp only at bound text ex
  have less : (S - 8 + -120).toNat = S.toNat - 128 := by
    rw [show S - 8 + -120 = S - word 128 by simp only [word]; bv_decide]
    exact StackArea.below_nat (by omega)
  have bp : S - 8 - 8 = S - word 256 + word 240 := by simp only [word]; bv_decide
  have base : S - word 256 + word 240 - 240 = S - word 256 := by simp only [word]; bv_decide
  have low : GoLocals writerAssert p H ⟨S - word 256, D - 256, 264⟩ g I start start methodArea
      [(248, 8, link)] 0 s.mem := opened call h 256 (by omega) rfl
  x86_block text
  simp only [zeroAdd, run.stack, run.thread]
  rw [show readLE s.mem (g + 16) 8 = _ from frame.read guard.2.2]
  refine ⟨user.read guard.2.1, ?_⟩
  erw [ite_eq_right (Execute.above (by rw [less]; omega))]
  x86_block text
  simp only [run.stack, bp]
  refine put user low code 240 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m1 seat text => ?_
  have seat := seat.forget (l' := [(248, 8, link)]) fun _ => .tail _
  x86_block text
  simp only [zeroAdd, base, arg]
  refine put user seat code 256 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m2 seat text => ?_
  have f := field user record.span 112 8 (by decide)
  x86_block text
  simp only [zeroAdd, arg, show readLE m2 (c + 112) 8 = _ from seat.frame.read f.2]
  refine ⟨f.1, ?_⟩
  by_cases none : readLE start (c + 112) 8 = 0
  · rw [ite_eq_right (by simpa using none), ite_eq_left none]
    exact ⟨by dsimp only; decide, _, .refl,
      ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, seat⟩, rfl, arg⟩
  rw [ite_eq_left (by simpa using none), ite_eq_right none]
  exact ⟨by dsimp only; decide, _, .refl,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, seat⟩, rfl, arg⟩

/-- The hash type in the low half of its register. -/
private theorem half_type (v : Args) :
    (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32
      (typeWord v))))).truncate 32 = v.hashType.toBitVec := by
  rw [typeWord]
  bv_decide

/-- The method can load the arguments of the signature hash. -/
private theorem loads {m : Memory} {a : StackArea} (user : Canonical p)
    (f : GoFrame p H a g I start m)
    (record : VerifierAt (fun x => p.readable x ∧ I x) start c v key sig annex) :
    (UserSpan p.readable (c + 88) 8 ∧ UserSpan p.readable (c + 72) 4 ∧
      UserSpan p.readable (c + 96) 8 ∧ UserSpan p.readable (c + 104) 8 ∧
      UserSpan p.readable (c + 136) 8 ∧ UserSpan p.readable (c + 144) 8 ∧
      UserSpan p.readable (c + 152) 8) ∧
    readLE m (c + 88) 8 = v.hashes ∧ readLE m (c + 72) 4 = typeWord v ∧
      readLE m (c + 96) 8 = v.tx ∧ readLE m (c + 104) 8 = v.index ∧
      readLE m (c + 136) 8 = v.prevs ∧ readLE m (c + 144) 8 = v.count := by
  have part (off k : Nat) (fits : off + k ≤ 160) := field user record.span off k fits
  have read (off k : Nat) (fits : off + k ≤ 160) :
      readLE m (c + word off) k = readLE start (c + word off) k := f.read (part off k fits).2
  exact ⟨⟨(part 88 8 (by decide)).1, (part 72 4 (by decide)).1, (part 96 8 (by decide)).1,
    (part 104 8 (by decide)).1, (part 136 8 (by decide)).1, (part 144 8 (by decide)).1,
    (part 152 8 (by decide)).1⟩,
    (read 88 8 (by decide)).trans record.hashes, (read 72 4 (by decide)).trans record.type,
    (read 96 8 (by decide)).trans record.tx, (read 104 8 (by decide)).trans record.index,
    (read 136 8 (by decide)).trans record.prevs, (read 144 8 (by decide)).trans record.count⟩

/-- The words that the method passes on the stack. -/
abbrev passing (list n link c : Word) : Fields := (8, 8, n) :: (0, 8, list) :: kept link c

/-- Without an annex the method passes no option. -/
theorem methodPlain (user : Canonical p)
    (h : InMethod p H sp g depth I start start (Runs (method + 43) sp g) (kept link c) cost s)
    (code : Linked p I start (method, btcdAMD64TaprootSigVerifierVerify)) (arg : s.regs 0 = c)
    (deep : 8 ≤ depth)
    (record : VerifierAt (fun x => p.readable x ∧ I x) start c v key sig annex) :
    CheckedArrives p s fun u =>
      InMethod p H sp g depth I start start (Calls here (method + 261) sp g)
        (passing 0 0 link c) cost u ∧ Passes v u.regs := by
  have run := h.run
  refine from_pc run.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7⟩, r1, r2, r3, r4, r5, r6⟩ := loads user h.locals.frame record
  x86_block text
  x86_block text
  simp only [zeroAdd, arg, run.stack, r1, r2, r3, r4, r5, r6]
  refine ⟨a1, a2, a3, a4, a5, a6, a7, put (x := 0) user h.locals code 0 8 (of_decide_eq_true rfl)
    (by decide) (fun _ => Scan.read_eight _ _ _) fun m1 seat text => ?_⟩
  x86_block text
  simp only [zeroAdd, run.stack]
  refine put (x := 0) user seat code 8 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m2 seat text => ?_
  x86_block text
  simp only [zeroAdd, run.stack]
  refine put (x := 0) user seat code 16 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m3 seat text => ?_
  x86_block text
  simp only [run.stack]
  have seat := seat.forget (l' := passing 0 0 link c) fun _ => .tail _
  exact ⟨below user seat.frame deep, by dsimp only; decide, _, .refl,
    ⟨.of (m := m3) (enters% run) (by decide), by exact seat.called deep⟩,
    ⟨rfl, half_type v, rfl, rfl, rfl, rfl⟩⟩

/-- The words that the method keeps during the allocation of the closure. -/
abbrev asking (link c ptr len cap : Word) : Fields :=
  (80, 8, cap) :: (88, 8, len) :: (96, 8, ptr) :: kept link c

/-- With an annex the method asks for a closure. -/
theorem methodAsk (user : Canonical p)
    (h : InMethod p H sp g depth I start start (Runs (method + 54) sp g) (kept link c) cost s)
    (code : Linked p I start (method, btcdAMD64TaprootSigVerifierVerify)) (arg : s.regs 0 = c)
    (deep : 8 ≤ depth) (at_ : s.regs 2 = readLE start (c + 112) 8)
    (record : VerifierAt (fun x => p.readable x ∧ I x) start c v key sig annex) :
    CheckedArrives p s fun u =>
      InMethod p H sp g depth I start start (Calls btcdAMD64NewObjectBase (method + 92) sp g)
        (asking link c (readLE start (c + 112) 8) (readLE start (c + 120) 8)
          (readLE start (c + 128) 8)) cost u ∧ u.regs 0 = GoType.annex.base := by
  have run := h.run
  refine from_pc run.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  have f1 := field user record.span 120 8 (by decide)
  have f2 := field user record.span 128 8 (by decide)
  x86_block text
  simp only [zeroAdd, run.stack, at_]
  refine put user h.locals code 96 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m0 seat text => ?_
  x86_block text
  simp only [zeroAdd, run.stack, arg, show readLE m0 (c + 120) 8 = _ from seat.frame.read f1.2]
  refine ⟨f1.1, put user seat code 88 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m1 seat text => ?_⟩
  x86_block text
  simp only [zeroAdd, run.stack, arg, show readLE m1 (c + 128) 8 = _ from seat.frame.read f2.2]
  refine ⟨f2.1, put user seat code 80 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m2 seat text => ?_⟩
  x86_block text
  simp only [run.stack]
  exact ⟨below user seat.frame deep, by dsimp only; decide, _, .refl,
    ⟨.of (m := m2) (enters% run) (by decide), by exact seat.called deep⟩,
    by change _ + _ = _; decide⟩

/-- A store to the frame keeps the fields of an object. -/
private theorem beside {heap : Memory} {fs : Fields} {n : Nat} {w : Word}
    (h : GoLocals writerAssert p H ⟨sp, depth, 264⟩ g I start start methodArea l cost m)
    (own : GoOwned p H ⟨sp, depth, 264⟩ I o n heap) (live : H.Grown 0 heap m)
    (fields : Holds m o fs) (within : ∀ f ∈ fs, f.1 + f.2.1 ≤ n) (off : Nat)
    (inner : off + 8 ≤ 264) :
    H.Grown 0 heap (storeLE 8 m (sp + word off) w) ∧
      Holds (storeLE 8 m (sp + word off) w) o fs := by
  have step := h.stored (w := w) off 8 inner
  refine ⟨live.trans step.grown, fun f mem => ?_⟩
  exact (step.read (((own.after live).safe).field f.1 f.2.1 (within f mem))
    (((own.after live).parts (rs := [(off, 8)]) h.frame (by simpa using inner)).field f.1 f.2.1
      (within f mem))).trans (fields f mem)

/-- A store to the frame that also keeps the fields of an object. -/
private theorem putBeside {pc fs : Word} {r : Nat → Word} {f : Flags} {heap : Memory}
    {known : Fields} {n : Nat} (user : Canonical p)
    (h : GoLocals writerAssert p H ⟨sp, depth, 264⟩ g I start start methodArea l cost m)
    (own : GoOwned p H ⟨sp, depth, 264⟩ I o n heap) (live : H.Grown 0 heap m)
    (fields : Holds m o known) (within : ∀ f ∈ known, f.1 + f.2.1 ≤ n)
    (code : Linked p I start (method, btcdAMD64TaprootSigVerifierVerify)) (off : Nat)
    (avoid : Avoid l [(off, 8)] 264) (fits : Within [(off, 8)] methodArea)
    (run : ∀ q, GoLocals writerAssert p H ⟨sp, depth, 264⟩ g I start start methodArea
      ((off, 8, w) :: l) cost q → H.Grown 0 heap q → Holds q o known →
      Mapped method btcdAMD64TaprootSigVerifierVerify q → CheckedArrives p ⟨pc, r, f, q, fs⟩ post)
    (inner : off + 8 ≤ 264 := by decide) :
    UserSpan p.writable (sp + word off) 8 ∧
      CheckedArrives p ⟨pc, r, f, storeLE 8 m (sp + word off) w, fs⟩ post := by
  have next := h.save (w := w) off 8 avoid fits inner (Scan.read_eight _ _ _)
  have kept := beside (w := w) h own live fields within off inner
  exact ⟨user.write (h.frame.held.high h.frame.held.write inner),
    run _ next kept.1 kept.2 (code.now next.frame)⟩

/-- A vector store to the frame that also keeps the fields of an object. -/
private theorem pairBeside {pc fs : Word} {r : Nat → Word} {f : Flags} {heap : Memory}
    {known : Fields} {n : Nat} (user : Canonical p)
    (h : GoLocals writerAssert p H ⟨sp, depth, 264⟩ g I start start methodArea l cost m)
    (own : GoOwned p H ⟨sp, depth, 264⟩ I o n heap) (live : H.Grown 0 heap m)
    (fields : Holds m o known) (within : ∀ f ∈ known, f.1 + f.2.1 ≤ n)
    (code : Linked p I start (method, btcdAMD64TaprootSigVerifierVerify)) (off : Nat)
    (avoid : Avoid l [(off, 8)] 264 ∧ Avoid l [(off + 8, 8)] 264)
    (fits : Within [(off, 8)] methodArea ∧ Within [(off + 8, 8)] methodArea)
    (run : ∀ q, GoLocals writerAssert p H ⟨sp, depth, 264⟩ g I start start methodArea l cost q →
      H.Grown 0 heap q → Holds q o known →
      Mapped method btcdAMD64TaprootSigVerifierVerify q → CheckedArrives p ⟨pc, r, f, q, fs⟩ post)
    (inner : off + 16 ≤ 264 := by decide) :
    UserSpan p.writable (sp + word off) 16 ∧
      CheckedArrives p ⟨pc, r, f, storeLE 8 (storeLE 8 m (sp + word off) w)
        (sp + word (off + 8)) w', fs⟩ post := by
  have one := (h.save (w := w) off 8 avoid.1 fits.1 (by dsimp only; omega)
    (Scan.read_eight _ _ _)).forget (l' := l) fun _ => .tail _
  have first := beside (w := w) h own live fields within off (by omega)
  have two := (one.save (w := w') (off + 8) 8 avoid.2 fits.2 (by dsimp only; omega)
    (Scan.read_eight _ _ _)).forget (l' := l) fun _ => .tail _
  have second := beside (w := w') one own first.1 first.2 within (off + 8) (by omega)
  exact ⟨user.write (h.frame.held.high h.frame.held.write inner),
    run _ two second.1 second.2 (code.now two.frame)⟩

/-- The fields of the closure that holds an annex. -/
abbrev closure (ptr len cap : Word) : Fields :=
  [(8, 8, ptr), (24, 8, cap), (16, 8, len), (0, 8, btcdAMD64KeyPathWithAnnexBase)]

/-- The method fills the closure and the slice of options. -/
theorem methodFill (user : Canonical p)
    (h : InMethod p H sp g depth I start start (Runs (method + 92) sp g)
      (asking link c ptr len cap) cost s)
    (code : Linked p I start (method, btcdAMD64TaprootSigVerifierVerify)) (arg : s.regs 0 = o)
    (own : GoLocals.Fresh p H ⟨sp, depth, 264⟩ I start s.mem [(o, 32)]) (deep : 8 ≤ depth)
    (quiet : Quiet p I start)
    (record : VerifierAt (fun x => p.readable x ∧ I x) start c v key sig annex) :
    CheckedArrives p s fun u =>
      InMethod p H sp g depth I start start (Calls here (method + 261) sp g)
        ((8, 8, 1) :: (0, 8, sp + 104) :: (104, 8, o) :: kept link c) cost u ∧
        Passes v u.regs ∧ Holds u.mem o (closure ptr len cap) ∧ H.Grown 0 s.mem u.mem := by
  have run := h.run
  refine from_pc run.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  have mine := (own _ (.head _)).1
  have stores : Filled o 32 s.mem [] s.mem :=
    ⟨.refl, List.forall_mem_nil _, List.forall_mem_nil _⟩
  have cell (f : Nat × Nat × Word) (mem : f ∈ asking link c ptr len cap) (inner : f.1 + f.2.1 ≤ 264)
      {m : Memory} {fs : Fields} (fill : Filled o 32 s.mem fs m) :
      readLE m (sp + word f.1) f.2.1 = f.2.2 :=
    (fill.writes.read (.single (mine.frame h.locals.frame inner).flip)).trans (h.know f mem)
  x86_block text
  simp only [zeroAdd, addZero, arg]
  refine fillBase (x := btcdAMD64KeyPathWithAnnexBase) user stores mine code.2.1 text 8
    (List.forall_mem_nil _) (by decide) (fun q => (Scan.read_eight _ _ _).trans
      (by change _ + _ = _; decide)) fun m0 stores text => ?_
  x86_block text
  simp only [zeroAdd, run.stack, arg, show readLE m0 (sp + 88) 8 = len from
    cell (88, 8, len) (by field_mem) (by change 96 ≤ 264; decide) stores]
  refine ⟨h.get user (by decide), fill (x := len) user stores mine code.2.1 text 16 8
    (by simp [Avoid]) (by decide) (fun _ => Scan.read_eight _ _ _) fun m1 stores text => ?_⟩
  x86_block text
  simp only [zeroAdd, run.stack, arg, show readLE m1 (sp + 80) 8 = cap from
    cell (80, 8, cap) (by field_mem) (by change 88 ≤ 264; decide) stores]
  refine ⟨h.get user (by decide), fill (x := cap) user stores mine code.2.1 text 24 8
    (by simp [Avoid]) (by decide) (fun _ => Scan.read_eight _ _ _) fun m2 stores text => ?_⟩
  have off : readLE m2 btcdAMD64Barrier 4 = 0 :=
    (stores.writes.read (mine.spare (quiet.1.mono fun _ h => h.2))).trans
      ((h.locals.frame.read (quiet.1.mono fun _ h => h.2)).trans quiet.2)
  x86_block text
  rw [show method + (120#64 + (7#64 + 8629297)) = btcdAMD64Barrier by decide, off]
  refine ⟨user.read (quiet.1.mono fun _ h => h.1), ?_⟩
  rw [ite_eq_right (by decide)]
  x86_block text
  simp only [zeroAdd, run.stack, show readLE m2 (sp + 96) 8 = ptr from
    cell (96, 8, ptr) (by field_mem) (by change 104 ≤ 264; decide) stores]
  refine ⟨h.get user (by decide), ?_⟩
  x86_block text
  simp only [zeroAdd, arg]
  refine fill (x := ptr) user stores mine code.2.1 text 8 8 (by simp [Avoid]) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m3 stores text => ?_
  have seat := h.locals.object own stores.writes
  have live : H.Grown 0 s.mem m3 :=
    (mine.own (C := writerAssert) (rs := [(o, 32)]) (.head _) stores.writes).grown
  have seat := seat.forget (l' := kept link c) fun f mem => .tail _ (.tail _ (.tail _ mem))
  have holds := stores.holds
  have within := stores.inside
  x86_block text
  simp only [zeroAdd, addZero, run.stack]
  refine pairBeside user seat mine live holds within code 104 (of_decide_eq_true rfl)
    (by decide) fun m4 seat live holds text => ?_
  x86_block text
  simp only [zeroAdd]
  refine pairBeside user seat mine live holds within code 120 (of_decide_eq_true rfl)
    (by decide) fun m5 seat live holds text => ?_
  x86_block text
  simp only [zeroAdd, run.stack, arg]
  refine putBeside user seat mine live holds within code 104 (of_decide_eq_true rfl)
    (by decide) fun m6 seat live holds text => ?_
  obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7⟩, r1, r2, r3, r4, r5, r6⟩ := loads user seat.frame record
  x86_block text
  simp only [zeroAdd, run.stack, show readLE m6 (sp + 256) 8 = c from
    seat.holds (256, 8, c) (by field_mem), r1, r2, r3, r4, r5, r6]
  refine ⟨h.get user (by decide), a1, a2, a3, a4, a5, a6, a7, ?_⟩
  refine putBeside user (seat.forget (l' := (104, 8, o) :: kept link c) fun _ mem => mem) mine live
    holds within code 0 (of_decide_eq_true rfl) (by decide) fun m7 seat live holds text => ?_
  x86_block text
  simp only [zeroAdd, run.stack]
  refine putBeside user seat mine live holds within code 8 (of_decide_eq_true rfl)
    (by decide) fun m8 seat live holds text => ?_
  x86_block text
  simp only [zeroAdd, run.stack]
  refine putBeside user seat mine live holds within code 16 (of_decide_eq_true rfl)
    (by decide) fun m9 seat live holds text => ?_
  x86_block text
  simp only [run.stack]
  have seat := seat.forget (l' := (8, 8, 1) :: (0, 8, sp + 104) :: (104, 8, o) :: kept link c)
    fun _ => .tail _
  have down : H.Grown 0 m9 (storeLE 8 m9 (sp - 8) (method + 261)) :=
    (pushed seat.frame deep).grown
  refine ⟨below user seat.frame deep, by dsimp only; decide, _, .refl,
    ⟨.of (m := m9) (enters% run) (by decide), by exact seat.called deep⟩,
    ⟨rfl, half_type v, rfl, rfl, rfl, rfl⟩, ?_, live.trans down⟩
  intro f mem
  exact ((pushed seat.frame deep).read (((mine.after live).safe).field f.1 f.2.1 (within f mem))
    fun _ no => by cases no).trans (holds f mem)

end BtcLean.Impl.ISA.X86.Taproot
