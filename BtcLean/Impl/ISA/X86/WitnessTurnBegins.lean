import BtcLean.Impl.ISA.LoopWitnessJob
import BtcLean.Impl.ISA.X86.LoopHalted
import BtcLean.Impl.ISA.X86.LoopSwitched
import BtcLean.Impl.ISA.X86.WitnessTurnStart

/-!
  # The start of the witness script on x86-64

  The witness program put its script on a new list. Step goes on with this script if it
  is not empty.

  Checked claims:
  * The loop calls Step for the first opcode of the witness script. The main stack has
    the stack of the program.
  * If the witness script is empty, then the engine is done with these items.
-/

namespace BtcLean.Impl.ISA.X86.WitnessTurn

open BtcLean.Impl.Btcd.RiscV (Memory Word readLE)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Loop

set_option maxRecDepth 65536

variable {j : Job} {lib : Library} {w : Turn} {m : Memory} {link new text : Word}
  {rest : List Item} {v : View} {cost d room spare : Nat} {S : Scripts} {s : State}
  {J : Word → Prop} {script : List UInt8}

/-- The loop is before the first opcode of the witness script, or that script is empty
and the engine is done. The memory was `m` at the end of the output script. -/
def Goes (j : Job) (w : Turn) (link : Word) (J : Word → Prop) (new text : Word) (room : Nat)
    (script : List UInt8) (rest : List Item) (spare : Nat) (m : Memory) (t : State) : Prop :=
  (script = [] ∧ Halted j w link rest m t) ∨
    (script ≠ [] ∧ Round (j.witness new text room script)
      (w.start J (rest.map Item.bytes) 0 spare) link t)

/-- The last part of Step needs these words of the engine. -/
theorem last_words (index : v.index = 2) (main : Word) :
    ∀ q ∈ [(152, 8, word 2), (160, 8, 0), (376, 8, 0), (136, 8, word 3), (128, 8, new), (80, 2, 0),
        (328, 8, 0)],
      q ∈ ({ v.setup with list := new, count := 3, limit := 4, items := rest.length } :
        WitnessStart.Setup).fields main := by
  unfold WitnessStart.Setup.fields
  rw [show v.setup.index = 2 from index]
  iterate 7
    refine List.forall_mem_cons.mpr ⟨by simp only [List.mem_cons, true_or, or_true], ?_⟩
  exact fun _ mem => absurd mem List.not_mem_nil

/-- From the place where all cases of the end of a script meet to the witness script, or
to the end of the loop. -/
theorem begins (N : TurnNeeds j lib d S)
    (B : Begun j w v (outer m (w.a.sp - word 248)) J new text room script rest cost m s)
    (two : j.pl.count = 2) (index : v.index = 2) (few : rest.length ≤ 1000)
    (parsed : Spend.Parses script) (closed : w.st.conditions = [])
    (mode : j.pl.tap = 0 ∧ readLE m (j.pl.vm + 392) 8 ≠ 0 ∧ readLE m (j.pl.vm + 384) 8 = 0)
    (top : 64 ≤ w.a.top) (hold : Holding link j.pl.vm w.a.sp m)
    (rich : cost + (script.length * j.fee + spare) ≤ j.H.room m) :
    Served j.p lib (fun t => GoSpent j.H w.a.sp (turnWords j.pl) cost m t.mem ∧
      Goes j w link J new text room script rest spare m t) s := by
  obtain ⟨run, self, M, G, E⟩ := B
  have h := M.ready
  have big : j.need + 256 ≤ w.a.depth := h.area.1
  have e0 : Engine j.p w.I j.ctx j.pl m := h.holds.engine
  have user := (N.clear _ _ h.extra).needs.slices.user
  have wide := turn_spent (w := w) M.spent
  have both := G.fresh
  have same := M.steady.1
  have frame := h.stretch_joined wide both
  have extra := j.steady _ (fun y => w.I y ∨ J y) _ s.mem h.extra
    fun y mem => ⟨.inl mem, same y mem⟩
  have board := (board (n := 2) (k := 3) (table := new) E e0.write
    (last_words index _)).joined frame (by omega) top
    (fun r one => switch_own (j := j.under 256) h r one)
    M.spent.grown fun y hit => (both y hit).2
  have kept : Kept j.p j.H turnLayout (w.a.sp - word 248) w.g (w.a.depth - 248)
      (fun y => w.I y ∨ J y) s.mem s.mem
      (stepSaved j.pl.vm (btcdAMD64ExecuteLoopBase + word 31) (outer m (w.a.sp - word 248))) 0
      s.mem :=
    ⟨frame.callee (k := 248) (by omega) (by change 312 ≤ _; omega) (by decide), .refl,
      M.kept.holds, M.kept.inside⟩
  refine Served.block (tail (S := fun _ => (script, text, room)) (N.code _ _ extra).step
    (N.code _ _ extra).tables user frame (by have := N.deep; omega) kept board run self (by decide)
    (by decide) fun i le lt => by
      obtain rfl : i = 2 := by omega
      exact G.entry) fun t T => ?_
  have total := M.spent.trans (advance_turn (switch_advance T.spent))
  obtain ⟨later, items, list⟩ := h.switched M.spent both T.spent
  have stack : Stacked j.p w.I t.mem (j.pl.vm + 296) j.pl.main 1003 rest :=
    items rest ⟨E.holds (296, 8, word rest.length) (by simp), by omega, G.rows, G.items⟩
  have scripts : readLE t.mem (j.pl.vm + 128) 8 = new ∧ readLE t.mem (j.pl.vm + 136) 8 = word 3 :=
    ⟨list.1.trans (E.holds (128, 8, new) (by simp)),
      list.2.trans (E.holds (136, 8, word 3) (by simp))⟩
  by_cases none : script = []
  · rw [show nextIndex (fun _ => (script, text, room)) 2 3 = 3 from
      ite_eq_left ⟨by decide, none⟩] at T
    exact .done ⟨total, .inl ⟨none, T.run, T.reply, T.holding hold, h, ⟨_, total⟩,
      ⟨3, 3, T.index, scripts.2, le_rfl, by decide⟩, stack, few⟩⟩
  rw [show nextIndex (fun _ => (script, text, room)) 2 3 = 2 from
    ite_eq_right fun yes => none yes.2] at T
  have clear : ∀ x, J x → ∀ r, r ∈ stillWords j.pl.vm ∨
      r ∈ cells j.pl w.conds w.room j.ctx.sigVersion → ¬Hits r x := fun x new r one hit => by
    have own : GoOwned j.p j.H w.a w.I r.1 r.2 m :=
      one.elim (h.holds.still r) (h.holds.owned r)
    obtain ⟨i, lt, rfl⟩ := hit.offset
    exact (both _ new).2 (own.safe.2 i lt).live
  have ready : Ready ((j.witness new text room script).under 256)
      (w.start J (rest.map Item.bytes) 0 spare) t.mem := by
    have left := total.grown.room
    refine Ready.program (j := j.under 256) h (ex := []) .none total
      (T.spent.frame frame fun y mem r one =>
        (owned_joined (switch_own (j := j.under 256) h r one) M.spent.grown
          fun y hit => (both y hit).2).apart y mem).rebase
      clear closed stack few ⟨scripts.1, ?_⟩ ?_ ?_ T.zeros (T.token (by decide)) parsed mode ?_
    · change _ = word (j.pl.count + 1)
      rw [two]
      exact scripts.2
    · change ScriptAt _ _ _ _ j.pl.count _ _ _
      rw [two]
      exact G.entry.kept fun y mem => ⟨mem, later y mem⟩
    · change _ = word j.pl.count
      rw [two]
      exact T.index
    · change script.length * j.fee + spare ≤ j.H.room t.mem
      omega
  refine Served.block (enters (j := j.witness new text room script)
    (N.loop _ _ ready.extra) user ready (by change 48 ≤ w.a.top; omega) (T.holding hold) T.stays
    T.run T.reply.1 T.reply.2) fun u ⟨round, mem⟩ => .done ⟨by rw [mem]; exact total,
      .inr ⟨none, round⟩⟩

end BtcLean.Impl.ISA.X86.WitnessTurn
