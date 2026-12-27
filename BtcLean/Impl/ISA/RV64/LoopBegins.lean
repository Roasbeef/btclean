import BtcLean.Impl.ISA.HandlerPhase
import BtcLean.Impl.ISA.LoopWitnessJob
import BtcLean.Impl.ISA.RV64.LoopRelist
import BtcLean.Impl.ISA.RV64.LoopVerified

/-!
  # The start of the last script in btcd's loop on RV64

  After a successful call of verifyWitnessProgram, Step installs the last script and
  returns to the loop. An empty last script is skipped, and then the engine is done.

  Checked claims:
  * The loop is before the first opcode of the last script, or the engine is done with
    the other items of the witness on the main stack.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Handler (ground home)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 100000

/-- The last script as the last entry of the list. -/
def programs (text : Word) (cap : Nat) (script : List UInt8) : Scripts :=
  fun _ => (script, text, cap)

/-- The loop `k` is before the first opcode of the last script, or that script is empty
and the engine is done. The place `w` is the one before the first opcode. -/
def Begun (j k : Job) (w : Turn) (link : Word) (script : List UInt8) (rest : List Item)
    (t : State) : Prop :=
  (script = [] ∧ w.spare ≤ j.H.room t.mem ∧ Resting j w link rest t) ∨
    (script ≠ [] ∧ Round k w link t)

variable {j : Job} {lib : Library} {w : Turn} {m heap : Memory} {link arr text : Word}
  {n cap cost size spare : Nat} {S : Scripts} {J : Word → Prop} {script : List UInt8}
  {rest : List Item} {r : Nat → Word} {v : Script.SigVersion} {c : Script.SignatureChecker}
  {weight : Int} {extra : (Word → Prop) → Memory → Prop}
  {steady : ∀ (I J : Word → Prop) (m heap : Memory), extra I m →
    (∀ x, I x → J x ∧ heap x = m x) → extra J heap}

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

/-- From the place where all cases of Step meet to the first opcode of the last script. The
rules `v` for the script are the ones of the engine. For a tapscript the record of the
script path has its first values. -/
theorem Verified.begins
    (V : Verified j w (btcdRV64ExecuteLoopBase + word 40) link j.pl.count cap cost J arr text size
      script rest m heap) (E : Extra j w (spareRows j.pl cap) m)
    (N : EndNeeds j lib S) (top : 40 ≤ w.a.top) (closed : w.st.conditions = [])
    (mode : ∀ op, Mode m j.pl op v) (weaker : ∀ I m, extra I m → j.extra I m)
    (tap : ∀ q ∈ tapWords j.pl.tap v,
      GoOwned j.p j.H w.a (fun x => w.I x ∨ J x) q.1 q.2 heap ∧
        ∀ p, p ∈ stillWords j.pl.vm ∨ p ∈ cells j.pl w.conds w.room j.ctx.sigVersion → Apart p q)
    (record : TapHolds j.p (fun x => w.I x ∨ J x) j.pl.tap
      (.initial (rest.map Item.bytes) weight) heap v)
    (more : extra (fun x => w.I x ∨ J x) heap)
    (parsed : Spend.Parses script)
    (rich : script.length * j.fee + (j.last v c extra steady arr text size script).hoard weight
      w.room + spare + cost ≤ w.spare)
    (self : r 5 = j.pl.vm) (stack : r 2 = w.a.sp - word 256) (thread : r 27 = w.g) :
    CheckedArrives j.p ⟨btcdRV64EngineStepBase + word 814, r, heap⟩ fun t =>
      Begun j (j.last v c extra steady arr text size script)
        (w.start J (rest.map Item.bytes) weight spare) link script rest t ∧
        (∀ x, w.I x ∨ J x → t.mem x = heap x) ∧
        GoSpent j.H w.a.sp (spareRows j.pl cap ++ turnWords j.pl) cost m t.mem := by
  obtain ⟨M, list, entry, held, few, off, clear⟩ := V
  have extra1 := j.steady _ _ _ heap M.ready.extra fun x mem => ⟨mem, M.same x mem⟩
  have F := M.frames.join off
  have own : ∀ q ∈ lastWords j.pl.vm, GoOwned j.p j.H w.a (fun x => w.I x ∨ J x) q.1 q.2 heap :=
    fun q mem => { (M.ready.last_own q mem).after M.spent.grown with
      apart := fun x one => one.elim ((M.ready.last_own q mem).apart x) fun new =>
        Nat.le_of_not_lt (last_clear clear x new q mem) }
  have size62 : j.pl.count + 1 < 2 ^ 62 := by have := N.few; omega
  refine Stepping.arrives (tail (S := programs text size script) (n := j.pl.count)
    (k := j.pl.count + 1) (table := arr) F self stack thread M.index list.2 ⟨size62, by omega⟩
    list.1 (N.version _ _ extra1) (fun i ge lt => by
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
  have left : script.length * j.fee + (j.last v c extra steady arr text size script).hoard weight
      w.room + spare ≤ j.H.room m2 := by
    have one : _ + w.spare ≤ j.H.room m := M.ready.enough
    have two : j.H.room m ≤ j.H.room m2 + cost := total.grown.room
    omega
  by_cases none : script = []
  · have eq : nextIndex (programs text size script) j.pl.count (j.pl.count + 1) =
        j.pl.count + 1 := ite_eq_left ⟨Nat.lt_succ_self _, none⟩
    rw [eq] at T
    let u : Visit := ⟨0, ⟨0, 0, []⟩, 0, w.st, w.a, w.g, w.I, w.conds, w.room⟩
    have old : Handler.Stage (ground j u m) u.a m := M.ready.holds.stage M.ready.frame
    have now : Handler.Stage (ground j u m2) u.a m2 := old.rebase frame same total.grown
    have home_ : ∀ x, J x → Outside (home (ground j u m2)) x := fun x new q mem => by
      refine Nat.le_of_not_lt (clear x new q (.inr ?_))
      have : q = (j.pl.vm + 296, 8) ∨ q = (j.pl.main, 24 * j.pl.rows) := by
        simpa [home, ground] using mem
      rcases this with rfl | rfl
      · exact List.mem_of_getElem? (i := 1) rfl
      · exact List.mem_of_getElem? (i := 5) rfl
    exact ⟨_, .refl, .inl ⟨none, by
        change spare ≤ _
        dsimp only; omega, rfl, T.stack, T.thread,
      ⟨T.reply.1.trans (ite_eq_right (Nat.lt_irrefl _)), T.reply.2⟩, hold,
      j.steady _ _ _ _ extra2 fun x mem => ⟨.inl mem, rfl⟩,
      now.later (J := J) (fun x new => F2.frame.off x (.inr new))
        (fun x new => F2.frame.safe x (.inr new)) home_,
      fun q one => { (M.ready.holds.still q one).after total.grown with
        apart := fun x mem => mem.elim ((M.ready.holds.still q one).apart x) fun new =>
          Nat.le_of_not_lt (clear x new q (.inl one)) },
      ⟨e.read.1, amount.mono fun _ => .inl⟩,
      ⟨_, _, T.index, count, le_rfl, size62⟩,
      ⟨kept.1, kept.2.1, kept.2.2.1, fun y mem => item_kept (kept.2.2.2 y mem)
        fun _ one => ⟨.inl one, rfl⟩⟩⟩, same2, total⟩
  have eq : nextIndex (programs text size script) j.pl.count (j.pl.count + 1) = j.pl.count :=
    ite_eq_right fun yes => none yes.2
  rw [eq] at T
  have lt : j.pl.count < j.pl.count + 1 := Nat.lt_succ_self _
  have tap2 : ∀ q ∈ tapWords j.pl.tap v, ∀ x, Hits q x → m2 x = heap x := fun q mem x hit => by
    obtain ⟨i, lt, rfl⟩ := hit.offset
    refine spent.kept _ ((tap q mem).1.safe.2 i lt) fun p one => Nat.le_of_not_lt fun bad => ?_
    exact last_clear (J := Hits q) (fun x one p mem' hit' => (tap q mem).2 p mem' x hit' one) _ hit
      p one bad
  have record2 : TapHolds j.p (fun x => w.I x ∨ J x) j.pl.tap
      (.initial (rest.map Item.bytes) weight) m2 v := by
    cases v with
    | base => trivial
    | witnessV0 => trivial
    | tapscript =>
      obtain ⟨even, one, two, range, flag, zero⟩ := record
      have own1 := (tap _ (.head _)).1.read
      have own2 := (tap _ (.tail _ (.head _))).1.read
      exact ⟨even, (read_first (tap2 _ (.head _)) own1.1 le_rfl).trans one,
        (read_first (tap2 _ (.tail _ (.head _))) own2.1 le_rfl).trans two, range, flag,
        (read_first (fun x hit => by
          obtain ⟨i, lt, rfl⟩ := hit.offset
          exact same2 _ (flag.2 i lt).2) flag.1 le_rfl).trans zero⟩
  have ready : Ready ((j.last v c extra steady arr text size script).under 256)
      (w.start J (rest.map Item.bytes) weight spare) m2 := {
    Primed.last (j := j.under 256) M.ready.toPrimed E total F2.frame clear closed kept
      ⟨table, count⟩ (entry.kept fun y mem => ⟨mem, same2 y mem⟩) T.index
      ⟨(T.high F 328 (by decide) (by decide)).trans M.zeros.1,
        (T.high F 376 (by decide) (by decide)).trans M.zeros.2, T.separator⟩
      (T.token lt) parsed (fun q mem => ⟨(tap q mem).1.after spent.grown, (tap q mem).2⟩) record2
      mode (steady _ _ _ _ more fun x mem => ⟨mem, same2 x mem⟩) left with
    small := show (rest.map Item.bytes).length + 0 ≤ 1000 by rw [List.length_map]; exact few }
  refine Stepping.arrives (enters (j := j.last v c extra steady arr text size script)
    (N.loop _ _ (weaker _ _ ready.extra)) ready top hold T.stack T.thread
    (T.reply.1.trans (ite_eq_left lt)) T.reply.2)
    fun t ⟨round, mem⟩ => ⟨t, .refl, .inr ⟨none, round⟩, ?_⟩
  rw [mem]
  exact ⟨same2, total⟩

end BtcLean.Impl.ISA.RV64.Loop
