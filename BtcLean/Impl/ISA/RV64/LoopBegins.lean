import BtcLean.Impl.ISA.LoopWitnessJob
import BtcLean.Impl.ISA.RV64.LoopRelist
import BtcLean.Impl.ISA.RV64.LoopVerified

/-!
  # The start of the witness script in btcd's loop on RV64

  After a successful call of verifyWitnessProgram, Step installs the witness script and
  returns to the loop. An empty witness script is skipped, and then the engine is done.

  Checked claims:
  * The loop is before the first opcode of the witness script, or the engine is done with
    the other items of the witness on the main stack.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Handler (ground)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 100000

/-- The witness script as the last entry of the list. -/
def programs (text : Word) (cap : Nat) (script : List UInt8) : Scripts :=
  fun _ => (script, text, cap)

/-- The loop is before the first opcode of the witness script, or that script is empty
and the engine is done. -/
def Begun (j : Job) (w : Turn) (link : Word) (J : Word → Prop) (arr text : Word)
    (size : Nat) (script : List UInt8) (rest : List Item) (spare : Nat) (t : State) : Prop :=
  (script = [] ∧ spare ≤ j.H.room t.mem ∧ Resting j w link rest t) ∨
    (script ≠ [] ∧ Round (j.witness arr text size script)
      (w.start J (rest.map Item.bytes) 0 spare) link t)

variable {j : Job} {lib : Library} {w : Turn} {m heap : Memory} {link arr text : Word}
  {n cap cost size spare : Nat} {S : Scripts} {J : Word → Prop} {script : List UInt8}
  {rest : List Item} {r : Nat → Word}

/-- The words that the last part of Step may change hold no new input. -/
theorem last_clear
    (clear : ∀ x, J x → ∀ r, r ∈ stillWords j.pl.vm ∨
      r ∈ cells j.pl w.conds w.room j.ctx.sigVersion → ¬Hits r x) :
    ∀ x, J x → ∀ q ∈ lastWords j.pl.vm, ¬Hits q x := by
  intro x new q one hit
  simp only [lastWords, List.mem_cons, List.not_mem_nil, or_false] at one
  rcases one with rfl | rfl | rfl
  · have part := Part.at_ (s := (j.pl.vm + 128, 40)) 24 8 (show 24 + 8 ≤ 40 by decide)
    rw [BitVec.add_assoc] at part
    exact clear x new (j.pl.vm + 128, 40) (.inl (.head _)) (part x hit)
  · exact clear x new _ (.inr (by simp [cells, openWords])) hit
  · exact clear x new (j.pl.vm + 176, 112) (.inl (.tail _ (.head _)))
      (Part.head (a := j.pl.vm + 176) (show 88 ≤ 112 by decide) x hit)

/-- From the place where all cases of Step meet to the first opcode of the witness script. -/
theorem Verified.begins
    (V : Verified j w (btcdRV64ExecuteLoopBase + word 40) link j.pl.count cap cost J arr text size
      script rest m heap) (E : Extra j w (spareRows j.pl cap) m)
    (N : EndNeeds j lib S) (top : 40 ≤ w.a.top) (closed : w.st.conditions = [])
    (mode : j.pl.tap = 0 ∧ readLE m (j.pl.vm + 392) 8 ≠ 0 ∧ readLE m (j.pl.vm + 384) 8 = 0)
    (parsed : Spend.Parses script) (rich : script.length * j.fee + spare + cost ≤ w.spare)
    (self : r 5 = j.pl.vm) (stack : r 2 = w.a.sp - word 256) (thread : r 27 = w.g) :
    CheckedArrives j.p ⟨btcdRV64EngineStepBase + word 814, r, heap⟩ fun t =>
      Begun j w link J arr text size script rest spare t ∧
        GoSpent j.H w.a.sp (spareRows j.pl cap ++ turnWords j.pl) cost m t.mem := by
  obtain ⟨M, list, entry, held, few, off, clear⟩ := V
  have extra := j.steady _ _ _ heap M.ready.extra fun x mem => ⟨mem, M.same x mem⟩
  have F := M.frames.join off
  have own : ∀ q ∈ lastWords j.pl.vm, GoOwned j.p j.H w.a (fun x => w.I x ∨ J x) q.1 q.2 heap :=
    fun q mem => { (M.ready.last_own q mem).after M.spent.grown with
      apart := fun x one => one.elim ((M.ready.last_own q mem).apart x) fun new =>
        Nat.le_of_not_lt (last_clear clear x new q mem) }
  have size62 : j.pl.count + 1 < 2 ^ 62 := by have := N.few; omega
  refine Stepping.arrives (tail (S := programs text size script) (n := j.pl.count)
    (k := j.pl.count + 1) (table := arr) F self stack thread M.index list.2 ⟨size62, by omega⟩
    list.1 (N.version _ _ extra) (fun i ge lt => by
      obtain rfl : i = j.pl.count := by omega
      exact entry) (own _ (.head _)) (own _ (.tail _ (.head _))) M.keeps)
    fun ⟨pc, r2, m2⟩ T => ?_
  have spent := T.spent F own
  have hold := T.hold F M.keeps M.hold
  have pc1 : pc = _ := T.pc
  rw [show btcdRV64ExecuteLoopBase + word 40 &&& ~~~1 = btcdRV64ExecuteLoopBase + word 40 by
    decide] at pc1
  subst pc1
  dsimp only at spent hold
  have same2 : ∀ x, w.I x ∨ J x → m2 x = heap x := fun x mem =>
    spent.kept x (F.frame.safe x mem) fun q one => (own q one).apart x mem
  have total : GoSpent j.H w.a.sp (spareRows j.pl cap ++ turnWords j.pl) cost m m2 :=
    (M.spent.trans ((advance_turn (last_advance spent)).wider
      (fun q one => List.mem_append_right _ one) le_rfl)).weaken (by omega)
  have F2 := F.after spent fun x mem q one => (own q one).apart x mem
  have kept := M.main_kept spent held
  have table : readLE m2 (j.pl.vm + 128) 8 = arr :=
    (T.low F 128 (by decide)).trans list.1
  have count : readLE m2 (j.pl.vm + 136) 8 = word (j.pl.count + 1) :=
    (T.low F 136 (by decide)).trans list.2
  obtain ⟨same, frame, _, _⟩ := M.ready.spread E total
  have extra2 := j.steady _ _ _ m2 M.ready.extra fun x mem => ⟨mem, same x mem⟩
  have e : Engine j.p w.I j.ctx j.pl m := M.ready.holds.engine
  have amount : Span w.I (j.pl.vm + 416) 8 :=
    e.fixed (j.pl.vm + 416, 8) (by simp [fixedWords])
  have left : script.length * j.fee + spare ≤ j.H.room m2 := by
    have one : _ + w.spare ≤ j.H.room m := M.ready.enough
    have two : j.H.room m ≤ j.H.room m2 + cost := total.grown.room
    omega
  by_cases none : script = []
  · have eq : nextIndex (programs text size script) j.pl.count (j.pl.count + 1) =
        j.pl.count + 1 := ite_eq_left ⟨Nat.lt_succ_self _, none⟩
    rw [eq] at T
    let v : Visit := ⟨0, ⟨0, 0, []⟩, 0, w.st, w.a, w.g, w.I, w.conds, w.room⟩
    have old : Handler.Stage (ground j v m) v.a m := M.ready.holds.stage M.ready.frame
    exact ⟨_, .refl, .inl ⟨none, by dsimp only; omega, rfl, T.stack, T.thread,
      ⟨T.reply.1.trans (ite_eq_right (Nat.lt_irrefl _)), T.reply.2⟩, hold, extra2,
      old.rebase frame same total.grown,
      fun r one => (M.ready.holds.still r one).after total.grown,
      ⟨e.read.1, amount⟩,
      ⟨_, _, T.index, count, le_rfl, size62⟩, kept, few⟩, total⟩
  have eq : nextIndex (programs text size script) j.pl.count (j.pl.count + 1) = j.pl.count :=
    ite_eq_right fun yes => none yes.2
  rw [eq] at T
  have lt : j.pl.count < j.pl.count + 1 := Nat.lt_succ_self _
  have ready : Ready ((j.witness arr text size script).under 256)
      (w.start J (rest.map Item.bytes) 0 spare) m2 :=
    Ready.program (j := j.under 256) M.ready E total F2.frame clear closed kept few
      ⟨table, count⟩ (entry.kept fun y mem => ⟨mem, same2 y mem⟩) T.index
      ⟨(T.high F 328 (by decide) (by decide)).trans M.zeros.1,
        (T.high F 376 (by decide) (by decide)).trans M.zeros.2, T.separator⟩
      (T.token lt) parsed mode left
  refine Stepping.arrives (enters (j := j.witness arr text size script)
    (N.loop _ _ ready.extra) ready top hold T.stack T.thread
    (T.reply.1.trans (ite_eq_left lt)) T.reply.2)
    fun t ⟨round, mem⟩ => ⟨t, .refl, .inr ⟨none, round⟩, ?_⟩
  rw [mem]
  exact total

end BtcLean.Impl.ISA.RV64.Loop
