import BtcLean.Impl.ISA.LoopScratch
import BtcLean.Impl.ISA.LoopStepped
import BtcLean.Impl.ISA.RV64.LoopExecute
import BtcLean.Impl.ISA.RV64.LoopStepCode
import BtcLean.Impl.ISA.RV64.LoopToken

/-!
  # One opcode in btcd's Step on RV64

  Step calls the tokenizer and executeOpcode and checks the size of the two
  stacks. The proof takes the theorem about executeOpcode and joins it with the
  blocks of Step.

  Checked claims:
  * Before the end of a script Step does what one step of the Script rule does,
    for every opcode and every state of the loop.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Handler (Body Ground Stage ground home)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Segwit (puts puts_changes puts_new puts_old)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (Published SliceHeader record word)
open BtcLean.Script (ScriptError Token)
open BtcLean.Script.Interpreter (step)

set_option maxRecDepth 100000

variable {j : Job} {lib : Library} {w : Turn} {m : Memory} {r : Nat → Word} {t : Token}
  {rest : List UInt8} {link vm sp : Word}

/-- The words that Step keeps in its frame while it calls: the link, the address
of the tokenizer record, and the engine in its argument slot. -/
def Keeps (link vm sp : Word) (m : Memory) : Prop :=
  readLE m (sp - word 256) 8 = link ∧ readLE m (sp - word 256 + word 248) 8 = vm + 176 ∧
    readLE m (sp - word 256 + word 264) 8 = vm

namespace Stepping

/-- One block after another. -/
theorem arrives {p : Permissions} {s : State} {mid out : State → Prop}
    (one : CheckedArrives p s mid) (two : ∀ t, mid t → CheckedArrives p t out) :
    CheckedArrives p s out := by
  obtain ⟨t, path, there⟩ := one
  obtain ⟨u, more, done⟩ := two t there
  exact ⟨u, path.trans more, done⟩

/-- Step reads the next opcode. -/
theorem fetches (h : Primed (j.under 256) w m) (deep : 360 ≤ w.a.depth)
    (few : j.pl.count < 2 ^ 63) (code : ∀ I m, j.extra I m → StepCode j.p I m)
    (lt : w.pos < j.ctx.script.length)
    (read : Token.read j.ctx.script[w.pos] (j.ctx.script.drop (w.pos + 1)) = some (t, rest))
    (stack : r 2 = w.a.sp) (thread : r 27 = w.g) (self : r 10 = j.pl.vm) :
    CheckedArrives j.p ⟨btcdRV64EngineStepBase, r, m⟩ fun s =>
      s.pc = btcdRV64EngineStepBase + word 114 ∧ s.regs 2 = w.a.sp - word 256 ∧
        s.regs 27 = w.g ∧ s.regs 10 = 1 ∧ Keeps (r 1) j.pl.vm w.a.sp s.mem ∧
        GoSpent j.H w.a.sp (nextWords w.a.sp j.pl.vm) 0 m s.mem ∧
        Published m s.mem (j.pl.vm + 176) j.pl.text btcdRV64Slot btcdRV64OpcodesBase
          btcdRV64SuccessBase btcdRV64Barrier j.ctx.script w.pos j.pl.cap t rest ∧
        SliceHeader s.mem (j.pl.vm + 176) j.pl.text w.pos j.pl.cap t := by
  have f := h.frame
  have top : 16 ≤ w.a.top := h.area.2
  have fr := f.callee (k := 256) (d := w.a.depth - 256) (top := 272) (by omega) (by omega) rfl
  have up : w.a.sp = w.a.sp - word 256 + 256 := (BitVec.sub_add_cancel _ _).symm
  have arg : w.a.sp - word 256 + word 264 = w.a.sp + word 8 := by
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have floor := f.held.deep
  have base : (w.a.sp - word 256).toNat = w.a.sp.toNat - 256 := StackArea.below_nat (by omega)
  have area : Span j.p.writable (w.a.sp - word 256) 272 := fr.held.base fr.held.write
  have c0 := code _ _ h.extra
  have e0 : Engine j.p w.I j.ctx j.pl m := h.holds.engine
  have bound : (readLE m (w.g + 16) 8).toNat + w.a.depth ≤ w.a.sp.toNat := f.bound
  refine arrives (opened (f := w.a.sp - word 256) c0.step.2.2 c0.step.1 (stack.trans up)
    (by rw [thread]; exact ⟨f.guard.1, f.guard.2.1⟩) (by
      rw [thread, BitVec.toNat_add, base, show (128 : Word).toNat = 128 from rfl]
      have := w.a.sp.isLt
      omega) area fr.aligned) fun ⟨_, r1, m1⟩ ⟨pc1, sp1, g1, self1, mem1⟩ => ?_
  dsimp only at pc1 sp1 g1 self1 mem1
  subst pc1
  have writes1 : Changes [(w.a.sp - word 256, 256), (w.a.sp + word 8, 8)] m m1 := by
    rw [mem1, ← arg]
    have := puts_changes (m := m) (sp := w.a.sp - word 256) (parts := [(0, 256), (264, 8)])
      (l := [(0, 8, r 1), (0, 8, r 1), (264, 8, r 10)]) rfl
    simp only [List.map_cons, List.map_nil] at this
    rwa [show w.a.sp - word 256 + word 0 = w.a.sp - word 256 from BitVec.add_zero _] at this
  obtain ⟨f1, h1, _, _, x1⟩ := h.scratch (by omega) writes1
  have c1 := code _ _ x1
  have e1 : Engine j.p w.I j.ctx j.pl m1 := h1.engine
  refine arrives (asks c1.step.2.2 c1.step.1 sp1 (self1.trans self) e1.read e1.lined.1 e1.index.1
    e1.scripts.2 e1.index.2 few area fr.aligned)
    fun ⟨_, r2, m2⟩ ⟨pc2, link2, sp2, g2, self2, mem2⟩ => ?_
  dsimp only at pc2 link2 sp2 g2 self2 mem2
  subst pc2
  have writes2 : Changes [(w.a.sp - word 256, 256), (w.a.sp + word 8, 8)] m m2 := by
    refine writes1.trans ?_
    rw [mem2]
    have := puts_changes (m := m1) (sp := w.a.sp - word 256) (parts := [(0, 256)])
      (l := [(248, 8, j.pl.vm + 176)]) rfl
    simp only [List.map_cons, List.map_nil] at this
    rw [show w.a.sp - word 256 + word 0 = w.a.sp - word 256 from BitVec.add_zero _] at this
    exact this.mono fun r mem => by
      obtain rfl := List.mem_singleton.mp mem
      exact .head _
  obtain ⟨f2, h2, token2, number2, x2⟩ := h.scratch (by omega) writes2
  have keeps2 : Keeps (r 1) j.pl.vm w.a.sp m2 := by
    have all : m2 = puts m (w.a.sp - word 256) [(0, 8, r 1), (0, 8, r 1), (264, 8, r 10),
        (248, 8, j.pl.vm + 176)] := by
      rw [mem2, mem1]
      rfl
    rw [all]
    refine ⟨?_, puts_new rfl, (puts_new rfl).trans self⟩
    have := puts_new (m := m) (sp := w.a.sp - word 256) (off := 0) (v := r 1)
      (l := [(0, 8, r 1), (0, 8, r 1), (264, 8, r 10), (248, 8, j.pl.vm + 176)]) rfl
    rwa [show w.a.sp - word 256 + word 0 = w.a.sp - word 256 from BitVec.add_zero _] at this
  have c2 := code _ _ x2
  have e2 : Engine j.p w.I j.ctx j.pl m2 := h2.engine
  have fr2 := f2.callee (k := 256) (d := w.a.depth - 256) (top := 272) (by omega) (by omega) rfl
  have own2 : GoOwned j.p j.H (w.a.callee 256 (w.a.depth - 256) 272) w.I (j.pl.vm + 176) 112 m2 :=
    h2.steps.2.callee f2 (by omega) (by omega)
  refine arrives (c2.finds fr2 (by change 104 ≤ w.a.depth - 256; omega) (by change 16 ≤ 272; decide)
    e2 own2 token2 lt read sp2 self2 (g2.trans (g1.trans thread)) (by rw [link2]; decide))
    fun ⟨_, r3, m3⟩ ⟨pc3, sp3, g3, yes3, writes3, done, slice⟩ => ?_
  dsimp only at pc3 sp3 g3 yes3 writes3 done slice
  refine ⟨_, .refl, pc3.trans link2, sp3, g3, yes3, ?_, ?_, ?_, slice⟩
  · have keep (off : Nat) (fits : off + 8 ≤ 272) (away : off = 0 ∨ 16 ≤ off) :
        readLE m3 (w.a.sp - word 256 + word off) 8 =
          readLE m2 (w.a.sp - word 256 + word off) 8 := by
      refine writes3.read fun q mem => ?_
      simp only [tokenWords, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl
      · intro i hi
        change 8 ≤ (w.a.sp - word 256 + word off + BitVec.ofNat 64 i -
          (w.a.sp - word 256 - word 104)).toNat
        have := w.a.sp.isLt
        have := area.1
        rw [BitVec.toNat_sub, StackArea.below_nat (by omega), BitVec.toNat_add, BitVec.toNat_add,
          base, word, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
        omega
      · exact Segwit.gap_disjoint (by dsimp only; omega) (by dsimp only; omega) (by omega)
      · intro i hi
        have := (own2.frame fr2 (off := off) (l := 8) fits).flip i hi
        dsimp only at this ⊢
        exact Nat.le_trans (by decide) this
    obtain ⟨one, two, three⟩ := keeps2
    have zero : w.a.sp - word 256 + word 0 = w.a.sp - word 256 := BitVec.add_zero _
    have k0 := keep 0 (by decide) (.inl rfl)
    rw [zero] at k0
    exact ⟨k0.trans one, (keep 248 (by decide) (.inr (by decide))).trans two,
      (keep 264 (by decide) (.inr (by decide))).trans three⟩
  · refine h.tokenized (k := 360) deep fun x away => ?_
    have := x.isLt
    have := w.a.sp.isLt
    have low := away (w.a.sp - word 360, 360) (.head _)
    have slot := away (w.a.sp + word 8, 8) (.tail _ (.head _))
    have tok := away (j.pl.vm + 176, 88) (.tail _ (.tail _ (.head _)))
    dsimp only at low
    rw [BitVec.toNat_sub, StackArea.below_nat (by omega)] at low
    refine (writes3 x fun q mem => ?_).trans (writes2 x fun q mem => ?_)
    · simp only [tokenWords, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl
      · change 8 ≤ (x - (w.a.sp - word 256 - word 104)).toNat
        rw [BitVec.toNat_sub, StackArea.below_nat (by omega), base]
        omega
      · change 8 ≤ (x - (w.a.sp - word 256 + word 8)).toNat
        rw [BitVec.toNat_sub, BitVec.toNat_add, base, word, BitVec.toNat_ofNat]
        omega
      · exact tok
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl
      · dsimp only
        rw [BitVec.toNat_sub, base]
        omega
      · exact slot
  · have at_ : j.pl.vm + 176 + 32 = j.pl.vm + 208 := by
      rw [BitVec.add_assoc]
      rfl
    unfold Published at done ⊢
    rw [at_] at done ⊢
    rwa [show readLE m2 (j.pl.vm + 208) 4 = readLE m (j.pl.vm + 208) 4 from number2] at done

/-- The state after an error of Step. The word `link` is the return address. -/
def Refused (sp g link : Word) (t : State) : Prop :=
  t.pc = link &&& ~~~1 ∧ t.regs 2 = sp ∧ t.regs 27 = g ∧ t.regs 11 ≠ 0

/-- A block of Step with an error value returns an error. -/
theorem fails {v : Visit} {off next : Nat} (step : Linked j.p v.I m
      (btcdRV64EngineStepBase, btcdRV64EngineStep)) (box : BoxCode (ground j v m) lib)
    (h : Holds j.p j.H v.a v.I j.ctx j.pl v.conds v.room v.st m)
    (f : GoFrame j.p j.H v.a v.g v.I m m) (deep : 256 ≤ v.a.depth) (top : 16 ≤ v.a.top)
    (fills : Fills off next) (ends : Fails next)
    (even : btcdRV64EngineStepBase + word next &&& ~~~1 = btcdRV64EngineStepBase + word next)
    (stack : r 2 = v.a.sp - word 256) (thread : r 27 = v.g)
    (saved : readLE m (v.a.sp - word 256) 8 = link) (room : j.H.charge 24 ≤ j.H.room m) :
    Served j.p lib (fun t => Refused v.a.sp v.g link t ∧
        ∀ rs, GoSpent j.H v.a.sp rs (j.H.charge 24) m t.mem)
      ⟨btcdRV64EngineStepBase + word off, r, m⟩ := by
  have stage := (h.stage f).callee (k := 256) (d := v.a.depth - 256) (top := 216 + 48) (by omega)
    (by omega) rfl
  have b : Body (ground j v m) (v.a.sp - word 256) (v.a.depth - 256) 216 24 [] m 0 [(0, link)] m :=
    ⟨stage, fun r mem => by
      obtain rfl := List.mem_singleton.mp mem
      exact (congrArg (readLE m · 8) (BitVec.add_zero _)).trans saved, .refl,
      fun r mem => absurd mem List.not_mem_nil⟩
  have fr := f.callee (k := 256) (d := v.a.depth - 256) (top := 272) (by omega) (by omega) rfl
  have area : Span j.p.writable (v.a.sp - word 256) 272 := fr.held.base fr.held.write
  refine .block (fills _ _ _ _ step.2.2 step.1 stack area fr.aligned)
    fun ⟨_, r1, m1⟩ ⟨pc1, link1, sp1, g1, type1, value1, x, y, z, mem1⟩ => ?_
  dsimp only at pc1 link1 sp1 g1 type1 value1 mem1
  subst pc1
  have b1 := b.puts (st := [(224, 8, x), (232, 8, y), (240, 8, z)]) (q := [(0, link)]) (by decide)
    rfl rfl
  rw [← mem1] at b1
  refine b1.box box link1 even sp1 type1 value1 rfl (by decide) rfl (by decide) (by decide)
    (by change 0 + j.H.charge 24 ≤ j.H.room m; omega) fun ⟨_, r2, m2⟩ pc2 sp2 g2 b2 _ => ?_
  dsimp only at pc2 sp2 g2 b2
  subst pc2
  have keep : readLE m2 (v.a.sp - word 256) 8 = link := by
    have := b2.words _ (.head _)
    rwa [show v.a.sp - word 256 + word 0 = v.a.sp - word 256 from BitVec.add_zero _] at this
  refine .block (ends _ _ _ _ link (step.now b2.stage.frame) step.1 sp2
    (slot_first 8 b2.low.1 b2.low.2.2 (by decide) (by decide)) keep)
    fun ⟨_, r3, m3⟩ ⟨pc3, sp3, g3, bad, mem3⟩ => .done ⟨⟨pc3, ?_, ?_, ?_⟩, fun rs => ?_⟩
  · exact sp3.trans (BitVec.sub_add_cancel _ _)
  · exact g3.trans (g2.trans (g1.trans thread))
  · rw [bad]
    decide
  · dsimp only at mem3 ⊢
    rw [mem3]
    have s := b2.spent
    have floor := f.held.deep
    have base : (v.a.sp - word 256).toNat = v.a.sp.toNat - 256 := StackArea.below_nat (by omega)
    have lim := v.a.sp.isLt
    have near : (v.a.sp - word 256 + word 216).toNat = v.a.sp.toNat - 40 := by
      rw [BitVec.toNat_add, base, word, BitVec.toNat_ofNat]
      omega
    have grown : j.H.Grown (0 + j.H.charge 24) m m2 := s.grown
    rw [Nat.zero_add] at grown
    refine ⟨grown, fun x safe _ => s.kept x (safe.deeper (by omega)) ?_⟩
    intro q mem
    obtain rfl := List.mem_singleton.mp mem
    have := x.isLt
    change 24 ≤ (x - (v.a.sp - word 256 + word (216 + 8))).toNat
    rw [BitVec.toNat_sub, BitVec.toNat_add, base, word, BitVec.toNat_ofNat]
    rcases safe.high with low | high <;> omega

end Stepping

/-- What the proof of Step needs besides the state of the loop. -/
structure StepNeeds (j : Job) (lib : Library) : Prop where
  /-- The code of Step and of the tokenizer with its tables. -/
  code : ∀ I m, j.extra I m → StepCode j.p I m
  /-- The conversion of an error. -/
  box : ∀ v m, j.extra v.I m → BoxCode (ground j v m) lib
  /-- executeOpcode does what the rule says. -/
  runs : Executes j lib
  /-- The stack for the tokenizer. -/
  deep : 104 ≤ j.need
  /-- The number of scripts is a signed number. -/
  few : j.pl.count < 2 ^ 63

/-- Step returned an error. The memory changed only where the loop may write. -/
def Rejects (j : Job) (w : Turn) (s t : State) : Prop :=
  Stepping.Refused w.a.sp w.g (s.regs 1) t ∧
    ∃ cost, GoSpent j.H w.a.sp
      (loopWords w.a.sp j.pl.vm ++ cells j.pl w.conds w.room j.ctx.sigVersion) cost s.mem t.mem

/-- After an opcode Step is at its test for the end of the script. -/
def Stepped (j : Job) (w w' : Turn) (s t : State) : Prop :=
  t.pc = btcdRV64EngineStepBase + word 250 ∧ t.regs 2 = w.a.sp - word 256 ∧
    t.regs 27 = w.g ∧ t.regs 5 = j.pl.vm ∧ Keeps (s.regs 1) j.pl.vm w.a.sp t.mem ∧
    Ready (j.under 256) w' t.mem ∧ ∃ cost, Went (j.under 256) w w' cost s.mem t.mem

open Stepping in
/-- Step reads the next opcode and calls executeOpcode, for stacks of any size. -/
theorem step_calls (code : ∀ I m, j.extra I m → StepCode j.p I m) (tall : 104 ≤ j.need)
    (few : j.pl.count < 2 ^ 63) (h : Primed (j.under 256) w m) (lt : w.pos < j.ctx.script.length)
    (read : Token.read j.ctx.script[w.pos] (j.ctx.script.drop (w.pos + 1)) = some (t, rest))
    (stack : r 2 = w.a.sp) (thread : r 27 = w.g) (self : r 10 = j.pl.vm) :
    CheckedArrives j.p ⟨btcdRV64EngineStepBase, r, m⟩ fun s =>
      Decodes j (w.fetched j 256 t) s ∧ s.regs 1 = btcdRV64EngineStepBase + word 214 ∧
        Keeps (r 1) j.pl.vm w.a.sp s.mem ∧
        GoSpent j.H w.a.sp (stepWords w.a.sp j.pl.vm) 0 m s.mem ∧
        TokenAt j.pl.vm j.pl.text j.ctx.script.length j.pl.cap (w.pos + t.byteSize) s.mem := by
  have deep : j.need + 256 ≤ w.a.depth := h.area.1
  have top : 16 ≤ w.a.top := h.area.2
  refine arrives (fetches h (by omega) few code lt read stack thread self)
    fun ⟨_, r1, mid⟩ ⟨pc1, sp1, g1, yes, keeps, first, done, slice⟩ => ?_
  dsimp only at pc1 sp1 g1 yes keeps first done slice
  subst pc1
  obtain ⟨there, token⟩ := h.fetch (k := 256) rfl (by decide) lt read first done slice .refl
  have code1 := code _ _ there.extra
  have e1 : Engine j.p w.I j.ctx j.pl mid := there.holds.engine
  obtain ⟨_, _, frame1, _⟩ := h.holds.between h.frame top (next_steps first)
  have low1 := frame1.callee (k := 256) (d := w.a.depth - 256) (top := 272) (by omega) (by omega)
    rfl
  have area1 : Span j.p.readable (w.a.sp - word 256) 272 := low1.held.base low1.held.read
  obtain ⟨⟨_, r2, m2⟩, path, pc2, link2, sp2, g2, a10, a11, a12, a13, a14, mem2⟩ :=
    passes code1.step.2.2 code1.step.1 sp1 yes area1 low1.aligned keeps.2.2 e1.read e1.lined.1
  dsimp only at pc2 link2 sp2 g2 a10 a11 a12 a13 a14 mem2
  subst pc2 mem2
  have field (off : Nat) : j.pl.vm + 176 + BitVec.ofNat 64 off =
      j.pl.vm + BitVec.ofNat 64 (176 + off) :=
    (BitVec.add_assoc _ _ _).trans (congrArg _ (BitVec.ofNat_add 176 off).symm)
  have opcode : readLE m2 (j.pl.vm + 216) 8 = record btcdRV64OpcodesBase t.opcode :=
    (congrArg (readLE m2 · 8) (field 40)).symm.trans done.2.2.2.2.1
  have ptr := (congrArg (readLE m2 · 8) (field 48)).symm.trans slice.1
  have size := (congrArg (readLE m2 · 8) (field 56)).symm.trans slice.2.1
  have cap : readLE m2 (j.pl.vm + 240) 8 =
      word (Tokenizer.sliceCapacity w.pos j.pl.cap t.opcode).toNat := by
    refine ((congrArg (readLE m2 · 8) (field 64)).symm.trans slice.2.2).trans ?_
    rw [word, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  exact ⟨_, path, {
    pc := rfl
    even := by dsimp only; rw [link2]; decide
    stack := sp2
    thread := g2.trans g1
    args := ⟨a10, a11.trans opcode, a12.trans ptr, a13.trans size, a14.trans cap⟩
    decoded := there }, link2, keeps, next_steps first, token⟩

/-- The words in the frame of Step survive a call. -/
theorem Keeps.call {rs : List (Word × Nat)} {cost : Nat} {mid out : Memory} {I : Word → Prop}
    (f : GoFrame j.p j.H w.a w.g I mid mid) (deep : 256 ≤ w.a.depth) (top : 16 ≤ w.a.top)
    (keeps : Keeps link vm w.a.sp mid)
    (done : GoSpent j.H (w.a.sp - word 256) (slots (w.a.sp - word 256) :: rs) cost mid out)
    (clear : ∀ x, ¬w.a.Off x → Outside rs x) : Keeps link vm w.a.sp out := by
  have kept (off : Nat) (place : off + 8 ≤ 8 ∨ 48 ≤ off) (high : off + 8 ≤ 256 + w.a.top) :
      readLE out (w.a.sp - word 256 + word off) 8 = readLE mid (w.a.sp - word 256 + word off) 8 :=
    spent_word f (by decide) deep done clear place high
  have k0 := kept 0 (.inl le_rfl) (by omega)
  rw [show w.a.sp - word 256 + word 0 = w.a.sp - word 256 from BitVec.add_zero _] at k0
  exact ⟨k0.trans keeps.1, (kept 248 (.inr (by decide)) (by omega)).trans keeps.2.1,
    (kept 264 (.inr (by decide)) (by omega)).trans keeps.2.2⟩

open Stepping in
/-- Before the end of the script Step does one step of the Script rule, if the arrays have room
for the opcode. -/
theorem step_opcode (N : StepNeeds j lib) (h : Primed (j.under 256) w m)
    (roomy : Roomy j.pl w.st t.opcode) (spare : j.H.charge 24 ≤ w.spare)
    (lt : w.pos < j.ctx.script.length)
    (read : Token.read j.ctx.script[w.pos] (j.ctx.script.drop (w.pos + 1)) = some (t, rest))
    (left : Spend.Parses rest) (stack : r 2 = w.a.sp) (thread : r 27 = w.g)
    (self : r 10 = j.pl.vm) :
    Served j.p lib (fun s =>
        (∃ e, step j.ctx t (w.pos + t.byteSize) w.st = .error e ∧
          Rejects j w ⟨btcdRV64EngineStepBase, r, m⟩ s) ∨
        ∃ w', step j.ctx t (w.pos + t.byteSize) w.st = .ok w'.st ∧
          w'.pos = w.pos + t.byteSize ∧ Stepped j w w' ⟨btcdRV64EngineStepBase, r, m⟩ s)
      ⟨btcdRV64EngineStepBase, r, m⟩ := by
  have deep : j.need + 256 ≤ w.a.depth := h.area.1
  have top : 16 ≤ w.a.top := h.area.2
  refine .block (step_calls N.code N.deep N.few h lt read stack thread self)
    fun s ⟨entry, link2, keeps, first, token⟩ => ?_
  have there : Fetched j (w.fetched j 256 t) s.mem := ⟨entry.decoded, roomy⟩
  obtain ⟨_, _, frame1, holds1⟩ := h.holds.between h.frame top first
  refine (N.runs (w.fetched j 256 t) s ⟨entry.pc, entry.even, entry.stack, entry.thread,
    entry.args, there⟩).bind fun ⟨_, r3, out⟩ ⟨⟨pc3, sp3, g3⟩, after⟩ => ?_
  dsimp only at pc3 sp3 g3 after
  rw [link2] at pc3
  subst pc3
  have extra3 : j.extra w.I out := j.steady _ _ _ out there.extra fun x mem =>
    ⟨mem, (there.holds.inputs (J := w.I) there.frame there.area.2.ge after.spent x mem).2⟩
  have code3 := N.code _ _ extra3
  have keeps3 := keeps.call frame1 (by omega) top after.spent holds1.cells_off
  have low1 := frame1.callee (k := 256) (d := w.a.depth - 256) (top := 272) (by omega) (by omega)
    rfl
  have area1 : Span j.p.readable (w.a.sp - word 256) 272 := low1.held.base low1.held.read
  have lined := low1.aligned
  have sp3' : r3 2 = w.a.sp - word 256 := sp3.trans entry.stack
  have g3' : r3 27 = w.g := g3.trans entry.thread
  have slot : DataAccess j.p.readable (w.a.sp - word 256) 8 :=
    slot_first 8 area1 lined (by decide) (by decide)
  have moved := after.stretch h (by decide) first
  cases res : fetchRule j.ctx (w.fetched j 256 t) with
  | error e =>
    rw [res] at after
    refine Served.block (stops code3.step.2.2 code3.step.1 sp3' after.bad slot keeps3.1)
      fun ⟨_, r4, m4⟩ ⟨pc4, sp4, g4, bad, mem4⟩ =>
        .done (.inl ⟨e, step_error res, ⟨pc4, ?_, ?_, ?_⟩,
          j.fee + j.hoard w.st.validationWeight w.room, ?_⟩)
    · exact sp4.trans (BitVec.sub_add_cancel _ _)
    · exact g4.trans g3'
    · rw [bad]
      exact after.bad
    · dsimp only at mem4 ⊢
      rw [mem4]
      exact moved
  | ok new =>
    rw [res] at after
    obtain ⟨nil, J, conds, room, _, land⟩ := after.landed h (by decide) first there token
    have e3 := land.holds.engine
    obtain ⟨items, main, depth, few, _⟩ := land.holds.stack
    obtain ⟨others, alt, depth', few', _⟩ := land.holds.altStack
    have low3 := land.frame.callee (k := 256) (d := w.a.depth - 256) (top := 272) (by omega)
      (by omega) rfl
    have area3 : Span j.p.readable (w.a.sp - word 256) 272 := low3.held.base low3.held.read
    have count : new.stack.length = items.length := by rw [main, List.length_map]
    have count' : new.altStack.length = others.length := by rw [alt, List.length_map]
    by_cases fits : items.length + others.length ≤ 1000
    · refine Served.block (counts code3.step.2.2 code3.step.1 sp3' nil area3 lined keeps3.2.2
        e3.read e3.write e3.lined.1 depth depth' fits)
        fun ⟨_, r4, m4⟩ ⟨pc4, sp4, g4, five, x, mem4⟩ => ?_
      dsimp only at pc4 sp4 g4 five mem4
      subst pc4 mem4
      have own := land.holds.steps.1
      have store : GoSpent j.H w.a.sp [(w.a.sp + word 8, 8), (j.pl.vm + 160, 8)] 0 out
          (storeLE 8 out (j.pl.vm + 160) x) := .store own (by simp)
          (.store (off := 0) (.head _) (by decide) (BitVec.add_zero _).symm _ _)
      obtain ⟨ready, went⟩ := land.ready h lt read left res (by omega) store
      refine .done (.inr ⟨_, step_ok res (by omega), rfl, rfl, sp4, g4.trans g3', five, ?_, ready,
        _, went⟩)
      have away (off : Nat) (inner : off + 8 ≤ 272) :
          readLE (storeLE 8 out (j.pl.vm + 160) x) (w.a.sp - word 256 + word off) 8 =
            readLE out (w.a.sp - word 256 + word off) 8 :=
        ((own.callee land.frame (k := 256) (d := w.a.depth - 256) (top := 272) (by omega)
          (by omega)).frame low3 (off := off) (l := 8) inner).flip.read_store _ _
      have a0 := away 0 (by decide)
      rw [show w.a.sp - word 256 + word 0 = w.a.sp - word 256 from BitVec.add_zero _] at a0
      exact ⟨a0.trans keeps3.1, (away 248 (by decide)).trans keeps3.2.1,
        (away 264 (by decide)).trans keeps3.2.2⟩
    · refine Served.block (exceeds code3.step.2.2 code3.step.1 sp3' nil area3 lined keeps3.2.2
        e3.read e3.lined.1 depth depth' (by omega) (by have := e3.wide.2; omega))
        fun ⟨_, r4, m4⟩ ⟨pc4, sp4, g4, mem4⟩ => ?_
      dsimp only at pc4 sp4 g4 mem4
      subst pc4 mem4
      let v : Visit := {
        op := 0, data := ⟨0, 0, []⟩, next := 0, st := new, a := w.a, g := w.g
        I := fun x => w.I x ∨ J x, conds := conds, room := room }
      have extra4 : j.extra v.I m4 := j.steady _ _ _ _ extra3 fun x mem => ⟨.inl mem, rfl⟩
      have enough : (j.ctx.script.length - w.pos) * j.fee +
        j.hoard w.st.validationWeight w.room + w.spare ≤ j.H.room m := h.enough
      have one : j.fee ≤ (j.ctx.script.length - w.pos) * j.fee :=
        Nat.le_mul_of_pos_left _ (by omega)
      have used := moved.grown.room
      refine (fails (v := v) (N.code _ _ extra4).step (N.box v m4 extra4) land.holds land.frame
        (by change 256 ≤ w.a.depth; omega) top large_fills large_fails (by decide) sp4
        (g4.trans g3') keeps3.1 (by omega)).mono fun s ⟨bad, spent⟩ => ?_
      exact .inl ⟨_, step_large res (by omega), bad, _, moved.trans (spent _)⟩

end BtcLean.Impl.ISA.RV64.Loop
