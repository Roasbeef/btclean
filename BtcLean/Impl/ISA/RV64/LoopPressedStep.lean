import BtcLean.Impl.ISA.LoopCrowd
import BtcLean.Impl.ISA.LoopWrap
import BtcLean.Impl.ISA.RV64.LoopPressedExecute
import BtcLean.Impl.ISA.RV64.LoopStep
import BtcLean.Impl.ISA.RV64.MethodBox

/-!
  # btcd's Step with more than 1,000 items on RV64

  Checked claims:
  * If a script starts with more than 1,000 items and its first opcode can add
    an item, then Step returns an error, as the Script rule says.
  * Step changes only the words of the loop and the header of the main stack.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.RV64.Method (ErrorNeeds Layout)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (Token)
open Stepping

set_option maxRecDepth 100000

variable {j : Job} {lib : Library} {w : Turn} {J : Word → Prop} {m : Memory} {s : State} {t : Token}
  {rest : List UInt8} {bulk : Nat}

/-- executeOpcode leaves an error or too many items for every opcode that can add an item. One
opcode may take `bulk` from the heap, because the table of the main stack can move. -/
def Pressing (j : Job) (lib : Library) (bulk : Nat) : Prop :=
  ∀ (v : Visit) (J : Word → Prop) (s : State), adds v.op ≠ 0 → Decodes (j.pay bulk) v s →
    Crammed (j.pay bulk) v J s.mem →
    Served j.p lib (fun t => Back s t ∧ Overrun (j.pay bulk) v s.mem (t.regs 10) t.mem) s

/-- Step returned an error after an opcode that found too many items. The table of the main stack
may have moved. -/
def Overturns (j : Job) (w : Turn) (s t : State) : Prop :=
  Stepping.Refused w.a.sp w.g (s.regs 1) t ∧ ∃ cost, GoSpent j.H w.a.sp
    (loopWords w.a.sp j.pl.vm ++ pushWords j w.conds w.room) cost s.mem t.mem

/-- A block of Step with an error value returns an error. The proof uses only the frame and the
inputs. -/
theorem fails_frame {p : Permissions} {H : GoHeap} {a : StackArea} {g link : Word} {off next : Nat}
    {r : Nat → Word} (step : Linked p J m (btcdRV64EngineStepBase, btcdRV64EngineStep))
    (needs : ErrorNeeds p lib H J m) (f : GoFrame p H a g J m m) (deep : 256 ≤ a.depth)
    (top : 16 ≤ a.top) (fills : Stepping.Fills off next) (ends : Stepping.Fails next)
    (even : btcdRV64EngineStepBase + word next &&& ~~~1 = btcdRV64EngineStepBase + word next)
    (stack : r 2 = a.sp - word 256) (thread : r 27 = g)
    (saved : readLE m (a.sp - word 256) 8 = link) (room : H.charge 24 ≤ H.room m) :
    Served p lib (fun t => Refused a.sp g link t ∧
        GoSpent H a.sp [(a.sp + word 8, 8)] (H.charge 24) m t.mem)
      ⟨btcdRV64EngineStepBase + word off, r, m⟩ := by
  have fr := f.callee (k := 256) (d := a.depth - 256) (top := 272) (by omega) (by omega) rfl
  have area : Span p.writable (a.sp - word 256) 272 := fr.held.base fr.held.write
  have b : Method.Stage p H ⟨256, 8⟩ [] (a.sp - word 256) g (a.depth - 256) J m m
      [(0, 8, link)] 0 m := by
    refine ⟨⟨fr, .refl, fun q mem => ?_, fun q mem => ?_⟩, .refl⟩
    · obtain rfl := List.mem_singleton.mp mem
      exact (congrArg (readLE m · 8) (BitVec.add_zero _)).trans saved
    · obtain rfl := List.mem_singleton.mp mem
      exact show 0 + 8 ≤ Layout.top ⟨256, 8⟩ by decide
  refine .block (fills _ _ _ _ step.2.2 step.1 stack area fr.aligned)
    fun u ⟨pc1, link1, sp1, g1, type1, value1, x, y, z, mem1⟩ => ?_
  have k1 := b.kept.save (w := x) (x := x) 224 8 (of_decide_eq_true rfl) (by decide)
    (Scan.read_eight _ _ _)
  have k2 := k1.save (w := y) (x := y) 232 8 (of_decide_eq_true rfl) (by decide)
    (Scan.read_eight _ _ _)
  have k3 := k2.save (w := z) (x := z) 240 8 (of_decide_eq_true rfl) (by decide)
    (Scan.read_eight _ _ _)
  have b1 := b.turn k3
  have place (k : Nat) : a.sp - word 256 + word 224 + BitVec.ofNat 64 k =
      a.sp - word 256 + word (224 + k) := by
    rw [BitVec.add_assoc, word, word, ← BitVec.ofNat_add]
  have code := k3.holds (224, 8, x) (by simp)
  have ptr := k3.holds (232, 8, y) (by simp)
  have len := k3.holds (240, 8, z) (by simp)
  refine b1.box (code := x) (ptr := y) (len := z) needs
    ⟨⟨pc1, sp1, g1.trans thread⟩, link1, mem1⟩ even type1 value1 (by decide)
    ⟨code, (congrArg (readLE _ · 8) (place 8)).trans ptr,
      (congrArg (readLE _ · 8) (place 16)).trans len⟩ (by omega) (of_decide_eq_true rfl)
    (by decide) fun ⟨_, r2, m2⟩ ⟨pc2, sp2, g2⟩ b2 _ => ?_
  dsimp only at pc2 sp2 g2 b2
  subst pc2
  have keep := b2.kept.holds (0, 8, link) (by simp)
  dsimp only at keep
  rw [show a.sp - word 256 + word 0 = a.sp - word 256 from BitVec.add_zero _] at keep
  have slot := b2.kept.load 0 (by decide) rfl
  rw [show a.sp - word 256 + word 0 = a.sp - word 256 from BitVec.add_zero _] at slot
  refine .block (ends _ _ _ _ link (step.now b2.kept.frame) step.1 sp2 slot keep)
    fun ⟨_, r3, m3⟩ ⟨pc3, sp3, g3, bad, mem3⟩ => .done ⟨⟨pc3, ?_, g3.trans g2, ?_⟩, ?_⟩
  · exact sp3.trans (BitVec.sub_add_cancel _ _)
  · rw [bad]
    decide
  · dsimp only at mem3 ⊢
    rw [mem3]
    refine (f.rise (k := 256) deep b2.effect fun q mem => ?_).weaken (by omega)
    simp only [Layout.area, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact .inl (.refl _)
    refine .inr ⟨_, .head _, ?_⟩
    rw [show a.sp - word 256 + word (256 + 8) = a.sp + word 8 by
      rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl]
    exact .refl _

/-- Step returns an error if there are too many items and the opcode can add one. -/
theorem step_pressed {r : Nat → Word} (code : ∀ I m, j.extra I m → StepCode j.p I m)
    (error : ∀ I m, j.extra I m → ErrorNeeds j.p lib j.H I m) (runs : Pressing j lib bulk)
    (tall : 104 ≤ j.need) (few : j.pl.count < 2 ^ 63) (h : Primed (j.under 256) w m)
    (c : Packed j w.a w.g w.I w.st J m) (some' : adds t.opcode ≠ 0)
    (room : bulk + j.hoard w.st.validationWeight w.room + j.H.charge 24 ≤ j.H.room m)
    (lt : w.pos < j.ctx.script.length)
    (read : Token.read j.ctx.script[w.pos] (j.ctx.script.drop (w.pos + 1)) = some (t, rest))
    (stack : r 2 = w.a.sp) (thread : r 27 = w.g) (self : r 10 = j.pl.vm) :
    Served j.p lib (fun u =>
      (∃ e, Script.Interpreter.step j.ctx t (w.pos + t.byteSize) w.st = .error e) ∧
        Overturns j w ⟨btcdRV64EngineStepBase, r, m⟩ u) ⟨btcdRV64EngineStepBase, r, m⟩ := by
  have low : j.need + 256 ≤ w.a.depth := h.area.1
  have top : 16 ≤ w.a.top := h.area.2
  refine .block (step_calls code tall few h lt read stack thread self)
    fun x ⟨entry, link, keeps, total, _⟩ => ?_
  have there := entry.decoded
  have crammed : Crammed j (w.fetched j 256 t) J x.mem := c.fetched h (by decide) total
  have space : j.H.room m ≤ j.H.room x.mem := by simpa using total.grown.room
  have rich : bulk + j.hoard w.st.validationWeight w.room ≤ j.H.room x.mem := by omega
  have at_ : Decodes (j.pay bulk) (w.fetched j 256 t) x := { entry with
    decoded := { there with rich := rich } }
  refine (runs _ J _ some' at_ { crammed with }).bind
    fun ⟨_, r3, out⟩ ⟨⟨pc3, sp3, g3⟩, over⟩ => ?_
  dsimp only at pc3 sp3 g3 over
  rw [link] at pc3
  subst pc3
  replace sp3 := sp3.trans entry.stack
  replace g3 := g3.trans entry.thread
  change r3 2 = w.a.sp - word 256 at sp3
  change r3 27 = w.g at g3
  obtain ⟨_, _, frame2, holds2⟩ := h.holds.between h.frame top total
  have own : ∀ q ∈ pushWords j w.conds w.room, GoOwned j.p j.H w.a J q.1 q.2 x.mem := by
    intro q mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact c.header.after total.grown
    · exact { holds2.owned q mem with
        apart := fun y one => (holds2.owned q mem).apart y (c.less y one) }
  have keeps3 := keeps.call frame2 (by omega) top over.1 (owned_outside own)
  have moved : GoSpent j.H w.a.sp (loopWords w.a.sp j.pl.vm ++ pushWords j w.conds w.room)
      (bulk + j.hoard w.st.validationWeight w.room) m out :=
    spent_stretch h (by decide) total over.1
  have frame := h.frame.fewer c.less c.guard
  have spare : ∀ y, J y →
      Outside (loopWords w.a.sp j.pl.vm ++ pushWords j w.conds w.room) y := fun y mem q one => by
    have steps := h.holds.steps
    rcases List.mem_append.mp one with one | one
    · exact outside_steps (a := w.a) (pl := j.pl)
        (frame.held.off_high (frame.off y mem) (by omega))
        (Nat.not_lt.mpr (steps.1.apart y (c.less y mem))) (Nat.not_lt.mpr
          (Nat.le_trans (show 88 ≤ 112 by decide) (steps.2.apart y (c.less y mem)))) q one
    · exact (own q one).apart y mem
  have frame3 := (moved.frame frame spare).rebase
  have extra3 : j.extra J out := j.steady _ _ _ out c.extra fun y mem =>
    ⟨mem, moved.kept y (frame.safe y mem) (spare y mem)⟩
  have code3 := code _ _ extra3
  have low3 := frame3.callee (k := 256) (d := w.a.depth - 256) (top := 272) (by omega) (by omega)
    rfl
  have area : Span j.p.readable (w.a.sp - word 256) 272 := low3.held.base low3.held.read
  have wrong := crowded_step (j := j) (k := 256) some' c.fresh.2 c.many
  have engine := h.holds.engine
  by_cases bad : r3 10 = 0
  · obtain ⟨⟨n, many, small, depth⟩, alone⟩ := over.2 bad
    refine Served.block (exceeds (k := 0) code3.step.2.2 code3.step.1 sp3 bad area low3.aligned
      keeps3.2.2 engine.read engine.lined.1 depth alone (by omega) (by omega))
      fun ⟨_, r4, m4⟩ ⟨pc4, sp4, g4, mem4⟩ => ?_
    dsimp only at pc4 sp4 g4 mem4
    subst pc4 mem4
    have used := moved.grown.room
    refine (fails_frame code3.step (error _ _ extra3) frame3 (by omega) top large_fills
      large_fails (by decide) sp4 (g4.trans g3) keeps3.1 (by omega)).mono
      fun z ⟨bad, spent⟩ => ⟨wrong, bad, _, moved.trans (spent.wider (fun r mem => by
        obtain rfl := List.mem_singleton.mp mem
        exact List.mem_append_left _ (.head _)) le_rfl)⟩
  · refine Served.block (stops code3.step.2.2 code3.step.1 sp3 bad
      (slot_first 8 area low3.aligned (by decide) (by decide)) keeps3.1)
      fun ⟨_, r4, m4⟩ ⟨pc4, sp4, g4, err, mem4⟩ => .done ⟨wrong, ⟨pc4, ?_, g4.trans g3, ?_⟩,
        bulk + j.hoard w.st.validationWeight w.room, ?_⟩
    · exact sp4.trans (BitVec.sub_add_cancel _ _)
    · rw [err]
      exact bad
    · dsimp only at mem4 ⊢
      rw [mem4]
      exact moved

end BtcLean.Impl.ISA.RV64.Loop
