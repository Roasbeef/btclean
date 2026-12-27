import BtcLean.Impl.ISA.TapscriptMade
import BtcLean.Impl.ISA.X86.FrameBeside
import BtcLean.Impl.ISA.X86.TapscriptClear
import BtcLean.Impl.ISA.X86.TreeSteps

/-!
  # The constructor of a tapscript signature verifier in btcd on x86-64

  newBaseTapscriptSigVerifier calls the constructor of the Taproot verifier only
  for a public key of 32 bytes. It passes the fields of the script engine. Every
  other key has an unknown type, and the result says so.

  Checked claims:
  * The call passes the transaction, the index, the spent outputs, the caches and
    the annex of the engine.
  * The result holds a copy of all words of the new record and the engine.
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

variable {p : Permissions} {H : GoHeap} {S sp g link vm o x y sc : Word} {D depth cost : Nat}
  {I : Word → Prop} {start first : Memory} {s : State} {l : Fields}
  {annex : Option (List UInt8)} {ext : ScriptPathExtension}

/-- The argument registers keep the values `r`. -/
def KeepsInputs (r r' : Nat → Word) : Prop := ∀ k ∈ [0, 1, 3, 6, 7, 8, 9], r' k = r k

/-- The prologue saves two arguments and starts the first loop. -/
theorem makerEnter (user : Canonical p) (code : Linked p I start makerText)
    (h : GoLocals writerAssert p H ⟨S, D, 344⟩ g I start start [(0, 344)] [] 0 s.mem)
    (deep : 160 ≤ D) (call : Calls maker link S g s) :
    CheckedArrives p s fun u =>
      InMaker p H (S - word 152) g (D - 152) I start start (Runs (maker + 56) (S - word 152) g)
        (early link (s.regs 0) (s.regs 7)) 0 u ∧ KeepsInputs s.regs u.regs ∧
        u.regs 2 = S - word 152 + word 152 ∧ u.regs 12 = word 4 := by
  have run := call.run
  refine from_pc run.pc ?_
  have frame := h.frame
  have text := code.now frame
  have ex := code.1
  have bound := frame.bound
  have guard := frame.guard
  dsimp only at bound text ex
  have less : (S - 8 + -16).toNat = S.toNat - 24 := by
    rw [show S - 8 + -16 = S - word 24 by simp only [word]; bv_decide]
    exact StackArea.below_nat (by omega)
  have bp : S - 8 - 8 = S - word 152 + word 136 := by simp only [word]; bv_decide
  have base : S - word 152 + word 136 - 136 = S - word 152 := by simp only [word]; bv_decide
  have low : GoLocals writerAssert p H ⟨S - word 152, D - 152, 496⟩ g I start start makerArea
      [(144, 8, link)] 0 s.mem := opened call h 152 (by omega) rfl
  x86_block text
  simp only [zeroAdd, run.stack, run.thread]
  rw [show readLE s.mem (g + 16) 8 = _ from frame.read guard.2.2]
  refine ⟨user.read guard.2.1, ?_⟩
  erw [ite_eq_right (Execute.above (by rw [less]; omega))]
  x86_block text
  simp only [run.stack, bp]
  refine put user low code 136 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m1 seat text => ?_
  have seat := seat.forget (l' := [(144, 8, link)]) fun _ => .tail _
  x86_block text
  simp only [zeroAdd, base]
  refine put user seat code 440 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m2 seat text => ?_
  x86_block text
  simp only [zeroAdd]
  refine put user seat code 464 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m3 seat text => ?_
  x86_block text 56
  simp only [zeroAdd]
  exact ⟨by dsimp only; decide, _, .refl,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, seat⟩,
    by simp [KeepsInputs, X86.put], rfl, rfl⟩

/-- After the first loop the length of the key selects the path. -/
theorem makerTest (user : Canonical p) (code : Linked p I start makerText)
    (h : InMaker p H sp g depth I start first (Runs (maker + 84) sp g) (early link x y) cost s)
    (at_ : s.regs 2 = sp + word 408) {n : Nat} (size : s.regs 3 = word n) (small : n < 2 ^ 64) :
    CheckedArrives p s fun u =>
      InMaker p H sp g depth I start first (Runs (if n = 32 then maker + 106 else maker + 520) sp g)
        (early link x y) cost u ∧ KeepsInputs s.regs u.regs := by
  have run := h.run
  refine from_pc run.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  have seat := h.locals
  clear_step user seat text code at_ 408
  clear_step user seat text code at_ 424
  x86_block text
  simp only [size]
  have eq : (word n == 32) = decide (n = 32) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
    refine ⟨fun same => ?_, fun same => by rw [same]; rfl⟩
    have := congrArg BitVec.toNat same
    rwa [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small] at this
  rw [eq]
  by_cases same : n = 32
  · rw [ite_eq_right (by simpa using same), ite_eq_left same]
    exact ⟨by dsimp only; decide, _, .refl,
      ⟨⟨by dsimp only; decide, run.stack, run.thread, run.low, run.high⟩, seat⟩, fun _ _ => rfl⟩
  rw [ite_eq_left (by simpa using same), ite_eq_right same]
  exact ⟨by dsimp only; decide, _, .refl,
    ⟨⟨by dsimp only; decide, run.stack, run.thread, run.low, run.high⟩, seat⟩, fun _ _ => rfl⟩

/-- The context of the script path in the engine at `vm`. -/
abbrev engineContext (m : Memory) (vm : Word) : Word := readLE m (vm + 424) 8

/-- The words that the constructor passes on the stack. -/
def engineWords (m : Memory) (vm : Word) : Nat → Word
  | 0 => readLE m (vm + 104) 8
  | 1 => readLE m (vm + 112) 8
  | 2 => readLE m (vm + 120) 8
  | 3 => readLE m (vm + 96) 8
  | 4 => readLE m (engineContext m vm) 8
  | 5 => readLE m (engineContext m vm + 8) 8
  | 6 => readLE m (engineContext m vm + 16) 8
  | _ => 0

/-- The constructor loads the fields of the engine and calls the constructor of
the Taproot verifier. -/
theorem makerCall (user : Canonical p) (code : Linked p I start makerText)
    (h : InMaker p H sp g depth I start first (Runs (maker + 106) sp g) (early link x y) cost s)
    (deep : 8 ≤ depth) (engine : EngineAt (fun x => p.readable x ∧ I x) start vm annex ext sc)
    (arg : s.regs 9 = vm) :
    CheckedArrives p s fun u =>
      InMaker p H sp g depth I start first (Calls build (maker + 247) sp g)
        (stacked (engineWords start vm) ++ late link vm) cost u ∧
        (∀ k ∈ [0, 1, 3, 6, 7, 8], u.regs k = s.regs k) ∧ u.regs 9 = vm + 8 ∧
        u.regs 10 = readLE start (vm + 72) 8 ∧ u.regs 11 = sc := by
  have run := h.run
  refine from_pc run.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  obtain ⟨block, cache, leaf⟩ := engine
  have context : LeafContext _ start (engineContext start vm) annex ext := leaf.2.2
  obtain ⟨x', known⟩ : ∃ x', x' = engineContext start vm := ⟨_, rfl⟩
  have part (off : Nat) (fits : off + 8 ≤ 56) :
      UserSpan p.readable (vm + word (72 + off)) 8 ∧ Span I (vm + word (72 + off)) 8 := by
    have := field user block off 8 fits
    rwa [BitVec.add_assoc, show (72 : Word) + word off = word (72 + off) from
      (BitVec.ofNat_add 72 off).symm] at this
  rw [← known] at context
  have inner := fun off (fits : off + 8 ≤ 60) => field user context.span off 8 fits
  have head := inner 0 (by decide)
  rw [show x' + word 0 = x' from BitVec.add_zero _] at head
  x86_block text
  simp only [zeroAdd, run.stack, arg]
  refine put user h.locals code 488 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m0 seat text => ?_
  x86_block text
  simp only [zeroAdd, run.stack]
  refine put user seat code 456 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m1 seat text => ?_
  x86_block text
  simp only [zeroAdd, run.stack]
  have seat := seat.forget (l' := [(456, 8, s.regs 1), (488, 8, vm), (144, 8, link)]) (by simp)
  refine put user seat code 440 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m2 seat text => ?_
  x86_block text
  simp only [zeroAdd, run.stack, arg]
  refine put user seat code 128 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m3 seat text => ?_
  have f := seat.frame
  obtain ⟨w, ws⟩ : ∃ w, w = engineWords start vm := ⟨_, rfl⟩
  have e0 : w 0 = readLE start (vm + 104) 8 := by rw [ws]; rfl
  have e1 : w 1 = readLE start (vm + 112) 8 := by rw [ws]; rfl
  have e2 : w 2 = readLE start (vm + 120) 8 := by rw [ws]; rfl
  have e3 : w 3 = readLE start (vm + 96) 8 := by rw [ws]; rfl
  have e4 : w 4 = readLE start x' 8 := by rw [ws, known]; rfl
  have e5 : w 5 = readLE start (x' + 8) 8 := by rw [ws, known]; rfl
  have e6 : w 6 = readLE start (x' + 16) 8 := by rw [ws, known]; rfl
  rw [← ws]
  x86_block text
  simp only [zeroAdd, run.stack, arg,
    show readLE m3 (vm + 72) 8 = _ from f.read (part 0 (by decide)).2,
    show readLE m3 (vm + 104) 8 = _ from f.read (part 32 (by decide)).2,
    show readLE m3 (vm + 112) 8 = _ from f.read (part 40 (by decide)).2,
    show readLE m3 (vm + 120) 8 = _ from f.read (part 48 (by decide)).2,
    show readLE m3 (vm + 88) 8 = sc from (f.read (part 16 (by decide)).2).trans cache,
    show readLE m3 (vm + 96) 8 = _ from f.read (part 24 (by decide)).2,
    show readLE m3 (vm + 424) 8 = x' from (f.read (leaf.1.mono fun _ h => h.2)).trans known.symm,
    show readLE m3 (x' + 0) 8 = readLE start x' 8 from
      (congrArg (readLE m3 · 8) (addZero x')).trans (f.read head.2),
    show readLE m3 (x' + 8) 8 = _ from f.read (inner 8 (by decide)).2,
    show readLE m3 (x' + 16) 8 = _ from f.read (inner 16 (by decide)).2]
  refine ⟨(part 0 (by decide)).1, (part 32 (by decide)).1, (part 40 (by decide)).1,
    (part 48 (by decide)).1, (part 16 (by decide)).1, (part 24 (by decide)).1,
    user.read (leaf.1.mono fun _ h => h.1), (congrArg (UserSpan p.readable · 8)
      (addZero x')).mpr head.1, (inner 8 (by decide)).1, (inner 16 (by decide)).1,
    put (x := w 0) user seat code 0 8 (of_decide_eq_true rfl) (by decide)
      (fun _ => (Scan.read_eight _ _ _).trans e0.symm) fun m4 seat text => ?_⟩
  x86_block text
  simp only [zeroAdd, run.stack]
  refine put (x := w 1) user seat code 8 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => (Scan.read_eight _ _ _).trans e1.symm) fun m5 seat text => ?_
  x86_block text
  simp only [zeroAdd, run.stack]
  refine put (x := w 2) user seat code 16 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => (Scan.read_eight _ _ _).trans e2.symm) fun m6 seat text => ?_
  x86_block text
  simp only [zeroAdd, run.stack]
  refine put (x := w 3) user seat code 24 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => (Scan.read_eight _ _ _).trans e3.symm) fun m7 seat text => ?_
  x86_block text
  simp only [zeroAdd, run.stack]
  refine put (x := w 4) user seat code 32 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => (Scan.read_eight _ _ _).trans e4.symm) fun m8 seat text => ?_
  x86_block text
  simp only [zeroAdd, run.stack]
  refine put (x := w 5) user seat code 40 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => (Scan.read_eight _ _ _).trans e5.symm) fun m9 seat text => ?_
  x86_block text
  simp only [zeroAdd, run.stack]
  refine put (x := w 6) user seat code 48 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => (Scan.read_eight _ _ _).trans e6.symm) fun m10 seat text => ?_
  x86_block text
  simp only [zeroAdd, run.stack,
    show readLE m10 (sp + 440) 8 = s.regs 0 from seat.holds (440, 8, _) (by field_mem),
    show readLE m10 (sp + 456) 8 = s.regs 1 from seat.holds (456, 8, _) (by field_mem),
    show readLE m10 (sp + 128) 8 = vm + 8 from seat.holds (128, 8, _) (by field_mem)]
  have get (off : Nat) (fits : off + 8 ≤ 496) : UserSpan p.readable (sp + word off) 8 :=
    user.read (seat.frame.held.high seat.frame.held.read fits)
  have seat := seat.forget (l' := stacked w ++ late link vm) fun f mem => by
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false]
      at mem ⊢
    tauto
  refine ⟨get 440 (by decide), get 456 (by decide), get 128 (by decide),
    below user seat.frame deep, by dsimp only; decide, _, .refl,
    ⟨.of (m := m10) (enters% run) (by decide), by exact seat.called deep⟩, ?_, rfl, rfl, rfl⟩
  simp [X86.put]

/-- The registers at the start of a loop. The register `d` holds the address, and
`c` counts. -/
def Starts (sp : Word) (d c : Nat) (r : Nat → Word) : Prop :=
  r d = sp + word 152 ∧ r c = word 4

/-- An error of the parse step leads to the second loop. -/
theorem makerFail (code : Linked p I start makerText)
    (h : InMaker p H sp g depth I start first (Runs (maker + 247) sp g) l cost s)
    (error : s.regs 3 ≠ 0) :
    CheckedArrives p s fun u =>
      InMaker p H sp g depth I start first (Runs (maker + 265) sp g) l cost u ∧
        Starts sp 2 6 u.regs ∧ u.regs 3 = s.regs 3 := by
  have run := h.run
  refine from_pc run.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  x86_block text
  rw [ite_eq_right (by simpa using error)]
  x86_block text 265
  simp only [zeroAdd, run.stack]
  exact ⟨by dsimp only; decide, _, .refl,
    ⟨⟨by dsimp only; decide, run.stack, run.thread, run.low, run.high⟩, h.locals⟩, ⟨rfl, rfl⟩, rfl⟩

/-- A new record leads to the third loop. -/
theorem makerGood (code : Linked p I start makerText)
    (h : InMaker p H sp g depth I start first (Runs (maker + 247) sp g) l cost s)
    (good : s.regs 3 = 0) :
    CheckedArrives p s fun u =>
      InMaker p H sp g depth I start first (Runs (maker + 329) sp g) l cost u ∧
        Starts sp 1 2 u.regs ∧ u.regs 0 = s.regs 0 := by
  have run := h.run
  refine from_pc run.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  x86_block text
  rw [ite_eq_left (by simpa using good)]
  x86_block text 329
  simp only [zeroAdd, run.stack]
  exact ⟨by dsimp only; decide, _, .refl,
    ⟨⟨by dsimp only; decide, run.stack, run.thread, run.low, run.high⟩, h.locals⟩, ⟨rfl, rfl⟩, rfl⟩

/-- The constructor returns the error. -/
theorem makerRefuse (user : Canonical p) (code : Linked p I start makerText)
    (h : InMaker p H sp g depth I start first (Runs (maker + 292) sp g) [(144, 8, link)] cost s)
    (at_ : s.regs 2 = sp + word 408) (canonical : link.toNat < 2 ^ 47) :
    CheckedArrives p s fun u => Runs link (sp + 152) g u ∧ u.regs 0 = s.regs 3 ∧
      GoLocals writerAssert p H ⟨sp, depth, 496⟩ g I start first makerArea [] cost u.mem := by
  have run := h.run
  refine from_pc run.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  have seat := h.locals
  dsimp only at text ex
  clear_step user seat text code at_ 408
  clear_step user seat text code at_ 424
  have g0 := view user (o := 136) (n := 8) seat.frame (by change _ ≤ 496; decide)
  have g1 := view user (o := 144) (n := 8) seat.frame (by change _ ≤ 496; decide)
  have back := seat.holds (144, 8, link) (.head _)
  x86_block text
  simp only [run.stack]
  exact ⟨g0, g1, (congrArg BitVec.toNat back).trans_lt canonical,
    ⟨back, rfl, run.thread, run.low, run.high⟩, seat.forget (List.forall_mem_nil _)⟩

/-- A key of another length has an unknown type. -/
theorem makerUnknown (user : Canonical p) (code : Linked p I start makerText)
    (h : InMaker p H sp g depth I start first (Runs (maker + 520) sp g) (early link x y) cost s)
    (canonical : link.toNat < 2 ^ 47) :
    CheckedArrives p s fun u => Runs link (sp + 152) g u ∧ u.regs 0 = 0 ∧
      GoLocals writerAssert p H ⟨sp, depth, 496⟩ g I start first makerArea [(152, 1, 4)] cost
        u.mem := by
  have run := h.run
  refine from_pc run.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  x86_block text
  simp only [zeroAdd, run.stack]
  refine put (x := 4) user h.locals code 152 1 (of_decide_eq_true rfl) (by decide)
    (fun _ => by simp [readLE, storeLE]) fun m0 seat text => ?_
  have g0 := view user (o := 136) (n := 8) seat.frame (by change _ ≤ 496; decide)
  have g1 := view user (o := 144) (n := 8) seat.frame (by change _ ≤ 496; decide)
  have back := seat.holds (144, 8, link) (by field_mem)
  x86_block text
  simp only [run.stack]
  exact ⟨g0, g1, (congrArg BitVec.toNat back).trans_lt canonical,
    ⟨back, rfl, run.thread, run.low, run.high⟩,
    seat.forget fun _ mem => List.mem_singleton.mp mem ▸ .head _⟩

/-- A vector move from offset `i` of the record to offset `d` of the frame. -/
local macro "copy_step " run:ident user:ident seat:ident text:ident code:ident at_:ident base:ident
    read:ident same:ident o:ident i:num d:num m:ident : tactic =>
  `(tactic|
    (x86_block $text
     simp only [zeroAdd, addZero, ($run).stack, $at_:ident, $base:ident]
     have low : readLE $m ($o + $i) 8 = _ := $same $seat $i (by decide)
     have high : readLE $m ($o + ($i + 8)) 8 = _ := $same $seat ($i + 8) (by decide)
     rw [low, high]
     refine ⟨$read $i (by decide), putWordsAt $user $seat $code $d (by simp only [word]; bv_decide)
       (by simp only [word]; bv_decide) (of_decide_eq_true rfl) (by decide)
       fun $m $seat $text => ?_⟩))

/-- The first `n` words of a new record at `o`, at offset 272 of the frame. -/
def recorded (m : Memory) (o : Word) (n : Nat) : Fields :=
  (List.range n).map fun i => (272 + 8 * i, 8, readLE m (o + word (8 * i)) 8)

/-- The constructor writes the kind and copies the first half of the record. -/
theorem copyLow (user : Canonical p) (code : Linked p I start makerText)
    (h : InMaker p H sp g depth I start first (Runs (maker + 356) sp g) (late link vm) 0 s)
    (at_ : s.regs 1 = sp + word 408) (a : s.regs 0 = o)
    (own : GoOwned p H ⟨sp, depth, 496⟩ I o 160 first)
    (base : GoFrame p H ⟨sp, depth, 496⟩ g I start first) :
    CheckedArrives p s fun u => InMaker p H sp g depth I start first (Runs (maker + 429) sp g)
      ((152, 1, 3) :: late link vm ++ recorded first o 10) 0 u ∧
      u.regs 1 = sp + 272 ∧ u.regs 0 = o := by
  have run := h.run
  refine from_pc run.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  have seat := h.locals
  have same {m : Memory} {l : Fields} (seat : GoLocals writerAssert p H ⟨sp, depth, 496⟩ g I start
      first makerArea l 0 m) (k : Nat) (fits : k + 8 ≤ 160) :
      readLE m (o + word k) 8 = readLE first (o + word k) 8 :=
    seat.effect.read (own.safe.field k 8 fits)
      ((own.parts (rs := makerArea) base (of_decide_eq_true rfl)).field k 8 fits)
  have read (k : Nat) (fits : k + 16 ≤ 160) : UserSpan p.readable (o + word k) 16 :=
    user.read (own.read.field k 16 fits)
  dsimp only at text ex
  clear_step user seat text code at_ 408
  clear_step user seat text code at_ 424
  x86_block text
  simp only [zeroAdd, run.stack]
  refine put (x := 3) user seat code 152 1 (of_decide_eq_true rfl) (by decide)
    (fun _ => by simp [readLE, storeLE]) fun m0 seat text => ?_
  x86_block text
  simp only [zeroAdd, addZero, run.stack, a]
  have low : readLE m0 o 8 = readLE first (o + word 0) 8 :=
    (congrArg (readLE m0 · 8) (BitVec.add_zero o).symm).trans (same seat 0 (by decide))
  have high : readLE m0 (o + 8) 8 = _ := same seat 8 (by decide)
  rw [low, high]
  refine ⟨by simpa [word] using read 0 (by decide), putWordsAt user seat code 272 rfl rfl
    (of_decide_eq_true rfl) (by decide) fun m0 seat text => ?_⟩
  copy_step run user seat text code a a read same o 16 288 m0
  copy_step run user seat text code a a read same o 32 304 m0
  copy_step run user seat text code a a read same o 48 320 m0
  copy_step run user seat text code a a read same o 64 336 m0
  exact ⟨by dsimp only; decide, _, .refl,
    ⟨⟨by dsimp only; decide, run.stack, run.thread, run.low, run.high⟩,
      seat.forget fun f mem => by
        simp only [recorded, List.range, List.range.loop, List.map, List.cons_append,
          List.nil_append, List.mem_cons] at mem ⊢
        tauto⟩, rfl, a⟩

/-- The words of the second half in the order of the stores. -/
private def upper (m : Memory) (o : Word) : Fields :=
  [18, 19, 16, 17, 14, 15, 12, 13, 10, 11].map fun i =>
    (272 + 8 * i, 8, readLE m (o + word (8 * i)) 8)

/-- The two halves are the whole record. -/
private theorem halves : ∀ f ∈ (152, 1, 3) :: (432, 8, vm) :: recorded start o 20,
    f ∈ (432, 8, vm) ::
      (upper start o ++ ((152, 1, 3) :: late link vm ++ recorded start o 10)) := by
  intro f mem
  rcases List.mem_cons.mp mem with rfl | mem
  · exact .tail _ (List.mem_append_right _ (.head _))
  rcases List.mem_cons.mp mem with rfl | mem
  · exact .head _
  obtain ⟨i, small, rfl⟩ := List.mem_map.mp mem
  refine .tail _ ?_
  rcases Nat.lt_or_ge i 10 with low | high
  · exact List.mem_append_right _
      (List.mem_append_right _ (List.mem_map_of_mem (List.mem_range.mpr low)))
  refine List.mem_append_left _ (List.mem_map_of_mem (f := fun i =>
    (272 + 8 * i, 8, readLE start (o + word (8 * i)) 8)) ?_)
  have small := List.mem_range.mp small
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  omega

/-- The constructor copies the second half of the record and the engine. -/
theorem copyHigh (user : Canonical p) (code : Linked p I start makerText)
    (h : InMaker p H sp g depth I start first (Runs (maker + 429) sp g)
      ((152, 1, 3) :: late link vm ++ recorded first o 10) 0 s)
    (at_ : s.regs 1 = sp + 272) (a : s.regs 0 = o)
    (own : GoOwned p H ⟨sp, depth, 496⟩ I o 160 first)
    (base : GoFrame p H ⟨sp, depth, 496⟩ g I start first) (canonical : link.toNat < 2 ^ 47) :
    CheckedArrives p s fun u => Runs link (sp + 152) g u ∧ u.regs 0 = 0 ∧ u.regs 3 = 0 ∧
      GoLocals writerAssert p H ⟨sp, depth, 496⟩ g I start first makerArea
        ((152, 1, 3) :: (432, 8, vm) :: recorded first o 20) 0 u.mem := by
  have run := h.run
  refine from_pc run.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  have seat := h.locals
  have same {m : Memory} {l : Fields} (seat : GoLocals writerAssert p H ⟨sp, depth, 496⟩ g I start
      first makerArea l 0 m) (k : Nat) (fits : k + 8 ≤ 160) :
      readLE m (o + word k) 8 = readLE first (o + word k) 8 :=
    seat.effect.read (own.safe.field k 8 fits)
      ((own.parts (rs := makerArea) base (of_decide_eq_true rfl)).field k 8 fits)
  have read (k : Nat) (fits : k + 16 ≤ 160) : UserSpan p.readable (o + word k) 16 :=
    user.read (own.read.field k 16 fits)
  obtain ⟨m0, stored⟩ : ∃ m0, m0 = s.mem := ⟨_, rfl⟩
  rw [← stored] at seat text ⊢
  dsimp only at text ex
  copy_step run user seat text code a at_ read same o 80 352 m0
  copy_step run user seat text code a at_ read same o 96 368 m0
  copy_step run user seat text code a at_ read same o 112 384 m0
  copy_step run user seat text code a at_ read same o 128 400 m0
  copy_step run user seat text code a at_ read same o 144 416 m0
  have back : readLE m0 (sp + 144) 8 = link := seat.holds (144, 8, link) (by
    simp only [List.cons_append, List.mem_cons]; tauto)
  x86_block text
  simp only [zeroAdd, run.stack, show readLE m0 (sp + 488) 8 = vm from
    seat.holds (488, 8, vm) (by simp only [List.cons_append, List.mem_cons]; tauto)]
  refine ⟨view user (o := 488) (n := 8) seat.frame (by change _ ≤ 496; decide),
    put (x := vm) user seat code 432 8 (of_decide_eq_true rfl) (by decide)
      (fun _ => Scan.read_eight _ _ _) fun m1 seat text => ?_⟩
  have g0 := view user (o := 136) (n := 8) seat.frame (by change _ ≤ 496; decide)
  have g1 := view user (o := 144) (n := 8) seat.frame (by change _ ≤ 496; decide)
  have back : readLE m1 (sp + 144) 8 = link := seat.holds (144, 8, link) (by
    simp only [List.cons_append, List.mem_cons]; tauto)
  x86_block text
  simp only [run.stack]
  refine ⟨g0, g1, (congrArg BitVec.toNat back).trans_lt canonical,
    ⟨back, rfl, run.thread, run.low, run.high⟩, ?_⟩
  exact seat.forget halves

end BtcLean.Impl.ISA.X86.Taproot
