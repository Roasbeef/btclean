import BtcLean.Impl.ISA.RV64.KeyPathOwned
import BtcLean.Impl.ISA.RV64.LoopCrossed
import BtcLean.Impl.ISA.RV64.LoopLaterExit
import BtcLean.Impl.ISA.RV64.LoopTapExit
import BtcLean.Impl.ISA.RV64.LoopTapMarked

/-!
  # A Taproot spend that verifyWitnessProgram decides, in btcd's loop on RV64

  Such a spend starts no script. After an error the loop returns it. After a success the
  Taproot data have a mark, and the final check does not look at the main stack.

  Checked claims:
  * `Passing.decided`: the loop is ready again after the call.
  * `decided_exits`: the loop returns nil if and only if the item before the program is
    true and the function accepts.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Handler (ground)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64.WitnessKeyPath (KeyPassed)
open BtcLean.Impl.ISA.RV64.WitnessTree (Around)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 100000

variable {j : Job} {lib : Library} {w : Turn} {m heap out : Memory} {link back ret_ wit o : Word}
  {S : Scripts} {r : Nat → Word} {t : State} {items : List Item}
  {i n count room cost price more : Nat} {ok : Prop}

/-- The bytes in use outside of the engine and of the stack below Step. -/
abbrev Beside (j : Job) (w : Turn) (heap : Memory) : Word → Prop :=
  Around j.H (w.a.sp - word 256) (w.a.depth - 256) j.pl.vm heap

/-- The function has decided a Taproot spend. Either it has made the Taproot data at `o`, or
it returned an error. In the second case it may have moved the main stack to another table. -/
def Answer (j : Job) (w : Turn) (price : Nat) (ok : Prop) (heap : Memory) (t : State) : Prop :=
  (∃ o, KeyPassed j.p j.H ⟨w.a.sp - word 256, w.a.depth - 256, 40⟩ w.g (Beside j w heap) j.pl.vm o
      (btcdRV64EngineStepBase + word 768) price ok heap t) ∨
    (¬ok ∧ t.pc = btcdRV64EngineStepBase + word 768 ∧ t.regs 2 = w.a.sp - word 256 ∧
      t.regs 27 = w.g ∧ t.regs 10 ≠ 0 ∧ GoSpent j.H (w.a.sp - word 256)
        (slots (w.a.sp - word 256) :: crossWords j.pl) price heap t.mem)

/-- Step calls verifyWitnessProgram at the memory `heap` after the output script, which ended at
`m`. -/
structure TapCalled (j : Job) (w : Turn) (m heap : Memory) : Prop where
  /-- The script has ended. -/
  done : w.pos = j.ctx.script.length
  /-- The list of scripts is full. -/
  free : Spare j w j.pl.count m
  /-- The list has not changed. -/
  listed : ∀ x, Hits (j.pl.vm + 128, 24) x → heap x = m x
  /-- The number of items on the main stack. -/
  count : ∃ k ≤ 1000, readLE heap (j.pl.vm + 296) 8 = word k

/-- A change of the pointer to the Taproot data keeps the main stack. -/
theorem Passing.main_over {rs : List (Word × Nat)} (h : Passing j w back link n rs cost m heap)
    (s : GoSpent j.H w.a.sp [(j.pl.vm + 424, 8)] more heap out)
    (st : Stacked j.p w.I heap (j.pl.vm + 296) j.pl.main j.pl.rows items) :
    Stacked j.p w.I out (j.pl.vm + 296) j.pl.main j.pl.rows items := by
  have fits := h.ready.holds.engine.read.1
  have main_ : (j.pl.main, 24 * j.pl.rows) ∈ cells j.pl w.conds w.room j.ctx.sigVersion :=
    List.mem_of_getElem? (i := 5) rfl
  have last : (j.pl.vm + 424, 8) ∈ stillWords j.pl.vm := by simp [stillWords]
  have kept (q : Word × Nat) (own : GoOwned j.p j.H w.a w.I q.1 q.2 m)
      (away : Apart q (j.pl.vm + 424, 8)) : ∀ x, Hits q x → out x = heap x := by
    intro x hit
    obtain ⟨i, lt, rfl⟩ := hit.offset
    refine s.kept _ ((own.after h.spent.grown).safe.2 i lt) fun r one => ?_
    obtain rfl := List.mem_singleton.mp one
    exact Nat.le_of_not_lt (away _ hit)
  have rows := kept (j.pl.main, 24 * j.pl.rows) (h.ready.late_own _ (.tail _ (.tail _ (.head _))))
    (h.ready.holds.clear _ last _ main_).symm
  have head := kept (j.pl.vm + 296, 8) (h.ready.late_own _ (.tail _ (.head _)))
    (field_apart fits 296 8 424 8 (by decide) (by decide))
  refine stacked_kept st (fun y mem => ⟨mem, s.kept y (h.frames.frame.safe y mem) fun r one => ?_⟩)
    (read_first head (h.ready.holds.engine.read.field 296 8 (by decide)).1 le_rfl) rows
    (h.ready.holds.cell_fits (i := 5) (by simp [cells, openWords]))
  obtain rfl := List.mem_singleton.mp one
  exact ((h.ready.holds.still _ last).apart y mem)

/-- The loop is ready again after the call. -/
theorem Passing.decided (h : Passing j w back link n (turnWords j.pl) cost m heap)
    (old : j.ctx.sigVersion ≠ .tapscript) (table : j.pl.table.toNat % 8 = 0)
    (done : w.pos = j.ctx.script.length) (deep : 640 ≤ w.a.depth) (top : 48 ≤ w.a.top)
    (K : KeyPassed j.p j.H ⟨w.a.sp - word 256, w.a.depth - 256, 40⟩ w.g (Beside j w heap) j.pl.vm
      o ret_ price ok heap t) :
    Passing (j.tapped o) w back link n (turnWords j.pl) (cost + price)
        (Loop.tapped j.pl.vm o m) t.mem ∧
      GoSpent j.H w.a.sp [(j.pl.vm + 424, 8)] price heap t.mem ∧
      ∀ i < 72, j.H.Safe w.a.sp t.mem (o + word i) ∧ ¬j.H.live heap (o + word i) := by
  have last : (j.pl.vm + 424, 8) ∈ stillWords j.pl.vm := by simp [stillWords]
  have own := (h.ready.holds.still _ last).after h.spent.grown
  have down : GoFrame j.p j.H ⟨w.a.sp - word 256, w.a.depth - 256, 40⟩ w.g w.I heap heap :=
    (h.stage.callee (k := 256) (d := w.a.depth - 256) (top := 48) (by omega) (by omega)
      rfl).frame.enter le_rfl (show 40 ≤ 48 by decide)
  have spent := K.spent down
  have s1 : GoSpent j.H (w.a.sp - word 256) [(w.a.sp - word 256 + word 8, 32)] price
      (Loop.tapped j.pl.vm o heap) t.mem :=
    GoSpent.tapped (rs := [(w.a.sp - word 256 + word 8, 32)]) spent (tapped_back own heap) K.held
  have s2 : GoSpent j.H (w.a.sp - word 256) (slots (w.a.sp - word 256) :: []) price
      (Loop.tapped j.pl.vm o heap) t.mem := s1.mono fun q mem => by
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨_, .head _, 0, (BitVec.add_zero _).symm, show 0 + 32 ≤ 40 by decide⟩
  have T := (h.tapped (o := o) old table done).called .none s2 nofun
  refine ⟨{ T with spent := late_spread (ex := []) T.spent }, ?_, fun i lt => ?_⟩
  · refine spent_up h.frames.frame (by decide) h.frames.area.1 (spent.mono fun q mem => ?_)
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨_, .head _, 0, (BitVec.add_zero _).symm, show 0 + 32 ≤ 40 by decide⟩
    · exact ⟨q, .tail _ mem, 0, (BitVec.add_zero _).symm, by omega⟩
  · have free := K.free (by omega) i lt
    exact ⟨GoHeap.fresh_safe h.frames.frame.used.whole free (K.own.safe.2 i lt).live, free⟩

/-- The mark stays through the last part of Step. -/
theorem _root_.BtcLean.Impl.ISA.RV64.WitnessKeyPath.KeyPassed.keeps_mark {S link : Word}
    {I : Word → Prop} {D : Nat}
    (K : KeyPassed j.p j.H ⟨S, D, 40⟩ w.g I j.pl.vm o link price ok heap t) (nil : t.regs 10 = 0)
    (safe : ∀ i < 72, j.H.Safe w.a.sp t.mem (o + word i))
    (field : Span (j.H.Safe w.a.sp t.mem) (j.pl.vm + 424) 8)
    (s : GoSpent j.H w.a.sp (lastWords j.pl.vm) more t.mem out)
    (small : j.pl.vm.toNat + 440 ≤ 2 ^ 64)
    (away : ∀ i < 72, ∀ q ∈ lastWords j.pl.vm, ¬Hits q (o + word i)) :
    Marked j.p j.pl.vm out := by
  have pointer : ∀ x, Hits (j.pl.vm + 424, 8) x → out x = t.mem x := fun x hit => by
    obtain ⟨i, lt, rfl⟩ := hit.offset
    refine s.kept _ (field.2 i lt) fun q one => Nat.le_of_not_lt fun inside => ?_
    simp only [lastWords, List.mem_cons, List.not_mem_nil, or_false] at one
    rcases one with rfl | rfl | rfl
    · exact field_apart small 424 8 152 8 (by decide) (by decide) _ hit inside
    · exact field_apart small 424 8 168 8 (by decide) (by decide) _ hit inside
    · exact field_apart small 424 8 176 88 (by decide) (by decide) _ hit inside
  refine ⟨o, (read_first pointer field.1 le_rfl).trans K.held, K.object.1, K.object.2.2.1,
    Eq.trans ?_ (K.marked nil)⟩
  have same := s.kept _ (safe 64 (by decide)) fun q one =>
    Nat.le_of_not_lt (away 64 (by decide) q one)
  simp only [readLE, BitVec.ofNat_eq_ofNat, BitVec.add_zero]
  rw [show out (o + 64#64) = t.mem (o + 64#64) from same]

/-- From the end of the script that leaves the output key to the return of the loop. -/
theorem decided_exits (F : Freed j w) (N : EndNeeds j lib S)
    (C : ∀ v m, j.extra v.I m → CheckCode (ground j v m) lib)
    (V : InputSlice j.p j.pl.vm i wit count room w.I m) (free : Spare j w j.pl.count m)
    (h : Ready (j.under 256) w m) (old : j.ctx.sigVersion ≠ .tapscript)
    (done : w.pos = j.ctx.script.length) (deep : 640 ≤ w.a.depth) (top : 48 ≤ w.a.top)
    (closed : w.st.conditions = []) (last : j.pl.count = j.pl.index + 1) (tap : j.pl.tap = 0)
    (kind : Stepping.Programmed j.pl.index (readLE m (j.pl.vm + 82) 1)
      (readLE m (j.pl.vm + 392) 8))
    (answer : ∀ heap r, Passing j w (btcdRV64ExecuteLoopBase + word 40) link j.pl.count
        (turnWords j.pl) (j.H.charge 24 + (j.H.charge 24 + j.H.charge 24)) m heap →
      TapCalled j w m heap →
      r 1 = btcdRV64EngineStepBase + word 768 → r 2 = w.a.sp - word 256 → r 27 = w.g →
      (r 10 = j.pl.vm ∧ r 11 = wit ∧ r 12 = word count ∧ r 13 = word room) →
      price ≤ j.H.room heap →
      Served j.p lib (Answer j w price ok heap) ⟨btcdRV64VerifyWitnessProgramBase, r, heap⟩)
    (rich : 3 * j.H.charge 24 + price ≤ w.spare)
    (stack : r 2 = w.a.sp - word 256) (thread : r 27 = w.g) (self : r 5 = j.pl.vm)
    (keeps : Keeps (btcdRV64ExecuteLoopBase + word 40) j.pl.vm w.a.sp m)
    (hold : Holding link j.pl.vm w.a.sp m) :
    Served j.p lib (Over j w link ((j.pl.vm + 288, 24) :: stretchWords j w)
        (TopTrue false w.st.stack ∧ ok) m)
      ⟨btcdRV64EngineStepBase + word 272, r, m⟩ := by
  have enough : w.spare ≤ j.H.room m := by
    have : _ + w.spare ≤ j.H.room m := h.enough
    omega
  have e : Engine j.p w.I j.ctx j.pl m := h.holds.engine
  refine (tests N C h (by omega) closed last tap kind (by omega) stack thread self keeps hold).bind
    fun ⟨pc1, r1, m1⟩ out => ?_
  rcases out with ⟨no, broke⟩ | ⟨yes, pc1, sp1, g1, zero, M, listed, its, _, few, held⟩
  · exact .done (broke.wider (fun q one => .tail _ (turn_stretch one))
      (iff_of_false id fun yes => no yes.1))
  dsimp only at pc1 sp1 g1 zero M listed held
  subst pc1
  refine Served.block (M.reads (V.steady fun x mem => ⟨mem, M.same x mem⟩) zero sp1 g1)
    fun ⟨_, r2, m2⟩ ⟨pc2, ret, sp2, g2, a0, a1, a2, a3, mem2⟩ => ?_
  dsimp only at pc2 ret sp2 g2 a0 a1 a2 a3 mem2
  subst pc2 mem2
  refine (answer _ _ M ⟨done, free, listed, _, few, held.1⟩ ret sp2 g2 ⟨a0, a1, a2, a3⟩ (by
    have := M.spent.grown.room
    omega)).bind fun ⟨pc3, r3, m3⟩ out => ?_
  rcases out with ⟨o, K⟩ | ⟨no, pc3, sp3, g3, bad, spent⟩
  swap
  · dsimp only at pc3 sp3 g3 bad spent
    subst pc3
    exact (F.breaks M N spent (fun _ => id) sp3 g3 bad).mono fun t broke =>
      broke.wider (fun _ => id) (iff_of_false id fun yes => no yes.2)
  have pc3 := K.pc
  have sp3 := K.stack
  have g3 := K.thread
  obtain ⟨M3, pointer, new⟩ := M.decided old free.table.1 done deep top K
  dsimp only at pc3 sp3 g3 M3 pointer new
  subst pc3
  have N' : EndNeeds (j.tapped o) lib S :=
    ⟨N.code, N.loop, N.clear, N.box, N.deep, N.few, N.version, N.entry, N.parsed⟩
  have back {t : State} {good : Prop}
      (L : Over (j.tapped o) w link (stretchWords (j.tapped o) w ++ tapWords o .tapscript) good
        (Loop.tapped j.pl.vm o m) t) :
      Over j w link ((j.pl.vm + 288, 24) :: stretchWords j w) good m t :=
    (L.untapped (rs := []) h old M.spent.grown fun i lt => (new i lt).2).wider (fun _ => .tail _)
      Iff.rfl
  by_cases bad : r3 10 = 0
  swap
  · have down : (w.a.sp - word 256).toNat % 8 = 0 := M3.frames.spans.2.2
    exact (M3.breaks N' (r := r3) (Stepping.program_fails M3.frames.step.2.2 M3.frames.step.1 bad
      sp3 M3.keeps.1 (slot_first 8 M3.frames.spans.1 down (by decide) (by decide)))
      g3 bad).mono fun t broke => back (broke.wider (fun q one =>
        List.mem_append_left _ (turn_stretch one))
        (iff_of_false id fun yes => bad (K.verdict.mpr yes.2)))
  obtain ⟨read3, _, align3⟩ := M3.frames.spans
  refine Served.block (Stepping.program_passes M3.frames.step.2.2 M3.frames.step.1 bad read3
    align3 sp3 M3.keeps.2.2) fun ⟨_, r4, m4⟩ ⟨pc4, sp4, g4, self4, mem4⟩ => ?_
  dsimp only at pc4 sp4 g4 self4 mem4
  subst pc4 mem4
  have small := e.read.1
  have owned := (h.tap_own.after M.spent.grown).after pointer.grown
  have scripts : readLE m4 (j.pl.vm + 136) 8 = word j.pl.count := by
    have own := (h.late_own (j.pl.vm + 128, 24) (.head _)).after M.spent.grown
    have := read_part (heap := m4) (m := m) (fun y hit => (?_ : m4 y = m2 y).trans (listed y hit))
      (e.read.field 128 24 (by decide)).1 (off := 8) (k := 8) (by decide)
    · rw [BitVec.add_assoc] at this
      exact this.trans e.scripts.2
    obtain ⟨i, lt, rfl⟩ := hit.offset
    refine pointer.kept _ (own.safe.2 i lt) fun q one => ?_
    obtain rfl := List.mem_singleton.mp one
    exact Nat.le_of_not_lt (field_apart small 128 24 424 8 (by decide) (by decide) _ hit)
  refine Served.block (M3.halts N' scripts (M.main_over pointer held) few self4 sp4 (g4.trans g3))
    fun t ⟨done_, _, final⟩ => ?_
  refine (done_.marked N.loop C top (by omega) fun heap one => ?_).mono fun u L =>
    back (L.wider (fun q one => List.mem_append_left _ (turn_stretch one))
      (iff_of_true trivial ⟨yes, K.verdict.mp bad⟩))
  refine K.keeps_mark bad (fun i lt => (new i lt).1) owned.safe
    ((final.trans (one.wider nofun le_rfl)).weaken le_rfl) small fun i lt q mem hit => ?_
  obtain ⟨l, lt', eq⟩ := Hits.offset (r := q) hit
  exact (new i lt).2 (eq ▸ (((h.last_own q mem).after M.spent.grown).safe.2 l lt').live)

end BtcLean.Impl.ISA.RV64.Loop
