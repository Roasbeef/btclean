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
  {rest : List Item} {v : View} {cost d room spare : Nat} {s : State}
  {J : Word → Prop} {script : List UInt8} {limit : Nat} {ex : List (Word × Nat)}
  {back : Word} {o : Nat → Word} {heap : Memory}

/-- The new inputs are apart from the words of the loop, and the frame of the loop allows
them. They were free, or they are in ranges that Step may write. -/
theorem Between.joined (h : Between j w back o ex cost m heap)
    (fresh : ∀ x, J x → j.H.live heap x ∧ (¬j.H.live m x ∨ ∃ r ∈ ex, Hits r x)) :
    GoFrame j.p j.H w.a w.g (fun x => w.I x ∨ J x) heap heap ∧
      ∀ x, J x → ∀ r, r ∈ stillWords j.pl.vm ∨
        r ∈ cells j.pl w.conds w.room j.ctx.sigVersion → ¬Hits r x := by
  have f := h.ready.frame
  refine ⟨h.steady.2.protect (fun x new => ?_) fun x new => ?_, fun x new q one hit => ?_⟩
  · rcases (fresh x new).2 with free | ⟨r, mem, inside⟩
    · exact f.used.free_off f.held free
    · obtain ⟨i, lt, rfl⟩ := inside.offset
      exact (h.free r mem).1.off.2 i lt
  · rcases (fresh x new).2 with free | ⟨r, mem, inside⟩
    · exact GoHeap.fresh_safe f.used.whole free (fresh x new).1
    · obtain ⟨i, lt, rfl⟩ := inside.offset
      exact ((h.free r mem).1.after h.spent.grown).safe.2 i lt
  · rcases (fresh x new).2 with free | ⟨r, mem, inside⟩
    · exact fresh_clear (J := fun y => y = x) h.ready (fun _ eq => eq ▸ free) x rfl q one hit
    · exact (h.free r mem).2 q one x inside hit

/-- The loop is before the first opcode of the witness script, or that script is empty
and the engine is done. The memory was `m` at the end of the script before. -/
def Goes (j : Job) (w : Turn) (link : Word) (ex : List (Word × Nat)) (J : Word → Prop)
    (new text : Word) (room : Nat) (script : List UInt8) (rest : List Item) (spare : Nat)
    (m : Memory) (t : State) : Prop :=
  (script = [] ∧ Halted j w link ex rest m t) ∨
    (script ≠ [] ∧ Round (j.witness new text room script)
      (w.start J (rest.map Item.bytes) 0 spare) link t)

/-- The last part of Step needs these words of the engine. -/
theorem last_words {n : Nat} (index : v.index = n) (count : v.count = n) (main : Word) :
    ∀ q ∈ [(152, 8, word n), (160, 8, 0), (376, 8, 0), (136, 8, word (n + 1)), (128, 8, new),
        (80, 2, 0), (328, 8, 0)],
      q ∈ ({ v.setup with
        list := new, count := v.count + 1, limit := limit, items := rest.length } :
          WitnessStart.Setup).fields main := by
  unfold WitnessStart.Setup.fields
  rw [show v.setup.index = n from index, count]
  iterate 7
    refine List.forall_mem_cons.mpr ⟨by simp only [List.mem_cons, true_or, or_true], ?_⟩
  exact fun _ mem => absurd mem List.not_mem_nil

/-- From the place where all cases of the end of a script meet to the witness script, or
to the end of the loop. -/
theorem begins (N : EndNeeds j lib d)
    (B : Begun j w v (outer m (w.a.sp - word 248)) J new limit text room script rest cost m s)
    (small : j.pl.count ≤ 3) (index : v.index = j.pl.count) (count : v.count = j.pl.count)
    (few : rest.length ≤ 1000)
    (parsed : Spend.Parses script) (closed : w.st.conditions = [])
    (mode : j.pl.tap = 0 ∧ readLE m (j.pl.vm + 392) 8 ≠ 0 ∧ readLE m (j.pl.vm + 384) 8 = 0)
    (top : 64 ≤ w.a.top) (hold : Holding link j.pl.vm w.a.sp m)
    (rich : cost + (script.length * j.fee + spare) ≤ j.H.room m) :
    Served j.p lib (fun t => GoSpent j.H w.a.sp (v.setup.rows ++ turnWords j.pl) cost m t.mem ∧
      Goes j w link v.setup.rows J new text room script rest spare m t) s := by
  obtain ⟨run, self, M, G, E⟩ := B
  have h := M.ready
  have big : j.need + 256 ≤ w.a.depth := h.area.1
  have e0 : Engine j.p w.I j.ctx j.pl m := h.holds.engine
  have user := (N.clear _ _ h.extra).needs.slices.user
  have same := M.steady.1
  obtain ⟨frame, clear⟩ := M.joined G.fresh
  have entry : ScriptAt j.p (fun y => w.I y ∨ J y) s.mem new j.pl.count text room script :=
    count ▸ G.entry
  have extra := j.steady _ (fun y => w.I y ∨ J y) _ s.mem h.extra
    fun y mem => ⟨.inl mem, same y mem⟩
  have board := (board (n := j.pl.count) (k := j.pl.count + 1) (table := new) E e0.write
    (last_words index count _)).joined frame (by omega) top
    (fun r one => switch_own (j := j.under 256) h r one)
    M.spent.grown (switch_clear rfl clear)
  have kept : Kept j.p j.H turnLayout (w.a.sp - word 248) w.g (w.a.depth - 248)
      (fun y => w.I y ∨ J y) s.mem s.mem
      (stepSaved j.pl.vm (btcdAMD64ExecuteLoopBase + word 31) (outer m (w.a.sp - word 248))) 0
      s.mem :=
    ⟨frame.callee (k := 248) (by omega) (by change 312 ≤ _; omega) (by decide), .refl,
      M.kept.holds, M.kept.inside⟩
  refine Served.block (tail (S := fun _ => (script, text, room)) (N.code _ _ extra).step
    (N.code _ _ extra).tables user frame (by have := N.deep; omega) kept board run self (by omega)
    (by decide) fun i le lt => by
      obtain rfl : i = j.pl.count := by omega
      exact entry) fun t T => ?_
  have total := M.spent.trans ((advance_turn (switch_advance T.spent)).wider
    (qs := v.setup.rows ++ turnWords j.pl) (fun _ => List.mem_append_right _) le_rfl)
  obtain ⟨later, items, list⟩ := h.switched M.spent.grown frame clear T.spent
  have stack : Stacked j.p w.I t.mem (j.pl.vm + 296) j.pl.main 1003 rest :=
    items rest ⟨E.holds (296, 8, word rest.length) (by simp), by omega, G.rows, G.items⟩
  have scripts : readLE t.mem (j.pl.vm + 128) 8 = new ∧
      readLE t.mem (j.pl.vm + 136) 8 = word (j.pl.count + 1) :=
    ⟨list.1.trans (E.holds (128, 8, new) (by simp)),
      list.2.1.trans (count ▸ E.holds (136, 8, word (v.count + 1)) (by simp))⟩
  by_cases none : script = []
  · rw [show nextIndex (fun _ => (script, text, room)) j.pl.count (j.pl.count + 1) =
      j.pl.count + 1 from ite_eq_left ⟨Nat.lt_succ_self _, none⟩] at T
    exact .done ⟨total, .inl ⟨none, T.run,
      ⟨T.reply.1.trans (ite_eq_right (Nat.lt_irrefl _)), T.reply.2⟩, T.holding hold, h, M.free,
      ⟨_, total⟩, ⟨_, _, T.index, scripts.2, le_rfl, by omega⟩, stack, few⟩⟩
  rw [show nextIndex (fun _ => (script, text, room)) j.pl.count (j.pl.count + 1) = j.pl.count from
    ite_eq_right fun yes => none yes.2] at T
  have ready : Ready ((j.witness new text room script).under 256)
      (w.start J (rest.map Item.bytes) 0 spare) t.mem := by
    have left := total.grown.room
    refine Ready.program (j := j.under 256) h M.free total
      (T.spent.frame frame fun y mem r one =>
        (owned_apart (switch_own (j := j.under 256) h r one) M.spent.grown
          fun y new => switch_clear rfl clear y new r one).apart y mem).rebase
      clear closed stack few scripts (entry.kept fun y mem => ⟨mem, later y mem⟩) T.index
      T.zeros (T.token (Nat.lt_succ_self _)) parsed mode ?_
    change script.length * j.fee + spare ≤ j.H.room t.mem
    omega
  refine Served.block (enters (j := j.witness new text room script)
    (N.loop _ _ ready.extra) user ready (by change 48 ≤ w.a.top; omega) (T.holding hold) T.stays
    T.run (T.reply.1.trans (ite_eq_left (Nat.lt_succ_self _))) T.reply.2)
    fun u ⟨round, mem⟩ => .done ⟨by rw [mem]; exact total, .inr ⟨none, round⟩⟩

end BtcLean.Impl.ISA.X86.WitnessTurn
