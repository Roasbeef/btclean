import BtcLean.Impl.ISA.LoopCrammed
import BtcLean.Impl.ISA.RV64.LoopLongNeeds
import BtcLean.Impl.ISA.RV64.LoopStowedLast

/-!
  # The start of a witness script with more than 1,000 items on RV64

  The witness program put its script on the list of scripts, and it put more than 1,000 items on
  the main stack. Step goes on with this script if it is not empty.

  Checked claims:
  * The loop calls Step for the first opcode of the script. The main stack is in the table that
    verifyWitnessProgram left.
  * If the script is empty, then the engine is done with these items.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Handler (ground home)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 100000

/-- The loop `k` calls Step for the first opcode of the script, or the script is empty and the
engine is done. The place `u` is the one before the first opcode. -/
def Proceeds (j k : Job) (w u : Turn) (link : Word) (ex : List (Word × Nat)) (script : List UInt8)
    (rest : List Item) (cost : Nat) (m : Memory) (t : State) : Prop :=
  GoSpent j.H w.a.sp (ex ++ (j.pl.vm + 288, 24) :: turnWords j.pl) cost m t.mem ∧
    u.spare ≤ j.H.room t.mem ∧
    ((script = [] ∧ Resting (j.moved k.pl.main k.pl.rows) w link rest t) ∨
      (script ≠ [] ∧ AtCall k u link t ∧
        Packed k u.a u.g u.I u.st (headless k.pl.vm u.I) t.mem))

variable {j : Job} {lib : Library} {w : Turn} {m heap : Memory} {link arr text main : Word}
  {capacity cost cap rows spare : Nat} {J : Word → Prop} {script : List UInt8} {rest : List Item}
  {S : Scripts} {r : Nat → Word}

/-- The engine is done with a stack in another table. -/
theorem Stowed.rests {t : State}
    (Y : Stowed j w (btcdRV64ExecuteLoopBase + word 40) link capacity cost J arr text cap script
      rest main rows m heap)
    (E : Extra j w (spareRows j.pl capacity) m) (F : Freed j w)
    (last : GoSpent j.H w.a.sp (lastWords j.pl.vm) 0 heap t.mem)
    (place : t.pc = btcdRV64ExecuteLoopBase + word 40 ∧ t.regs 2 = w.a.sp ∧ t.regs 27 = w.g)
    (reply : t.regs 10 = 1 ∧ t.regs 11 = 0) (hold : Holding link j.pl.vm w.a.sp t.mem)
    (small : j.pl.count + 1 < 2 ^ 62)
    (index : readLE t.mem (j.pl.vm + 152) 8 = word (j.pl.count + 1))
    (count : readLE t.mem (j.pl.vm + 136) 8 = word (j.pl.count + 1)) :
    Resting (j.moved main rows) w link rest t := by
  obtain ⟨same, frame, extra⟩ := Y.kept E F
  obtain ⟨later, now, held, one, two⟩ := Y.later E F last
  have old := Y.ready
  have e : Engine j.p w.I j.ctx j.pl m := old.holds.engine
  have grown := Y.spent.grown.trans last.grown
  have thin {o : Word} {n : Nat}
      (own : GoOwned j.p j.H w.a (fun x => w.I x ∨ J x) o n t.mem) : GoOwned j.p j.H w.a w.I o n
        t.mem := owned_fewer own fun _ => .inl
  obtain ⟨table, away⟩ := Y.table
  let u : Visit := ⟨0, ⟨0, 0, []⟩, 0, w.st, w.a, w.g, w.I, w.conds, w.room⟩
  have first : Handler.Stage (ground j u m) u.a m := old.holds.stage old.frame
  have amount : Span w.I (j.pl.vm + 416) 8 :=
    e.fixed (j.pl.vm + 416, 8) (by simp [fixedWords])
  exact {
    pc := place.1
    stack := place.2.1
    thread := place.2.2
    reply := reply
    hold := hold
    extra := j.steady _ _ _ _ extra fun x mem => ⟨mem.1, later x (.inl mem.1)⟩
    stage := {
      frame := now.fewer (fun _ => .inl) old.frame.guard.2.2
      lined := ⟨e.lined.1, Y.lined⟩
      read := e.read
      fixed := first.fixed
      header := by
        refine ⟨one, two, Eq.trans ?_ first.header.2.2⟩
        refine Taproot.read_kept (P := headless j.pl.vm w.I) (fun x mem =>
          (later x (.inl mem.1)).trans (same x mem)) ?_
        have := first.fixed.2.field 8 1 (by decide)
        rw [show (ground j u m).vm + 304 + BitVec.ofNat 64 8 = j.pl.vm + 312 from
          BitVec.add_assoc _ _ _] at this
        exact ⟨this.1, fun i lt => ⟨this.2 i lt, field_apart e.read.1 312 1 288 24 (by decide)
          (by decide) _ (hits_offset lt)⟩⟩
      wide := ⟨Y.wide.1, Nat.lt_trans Y.wide.2 (by decide)⟩
      depth := (old.holds.owned _ (List.mem_of_getElem? (i := 1) rfl)).after grown
      rows := thin (table.after last.grown)
      apart := fun i lt => Nat.le_of_not_lt fun inside =>
        away (j.pl.vm + 296, 8) (.inr (by simp [restCells, openWords])) _ inside
          (hits_offset lt) }
    still := fun r one => (old.holds.still r one).after grown
    amount := ⟨e.read.1, amount⟩
    index := ⟨_, _, index, count, le_rfl, small⟩
    held := ⟨held.1, held.2.1, held.2.2.1, fun x mem => item_kept (held.2.2.2 x mem)
      fun _ one => ⟨one.1, rfl⟩⟩ }

/-- From the place where all cases of the end of a script meet to the first opcode of the script,
or to the end of the loop. -/
theorem Stowed.begins
    (Y : Stowed j w (btcdRV64ExecuteLoopBase + word 40) link capacity cost J arr text cap script
      rest main rows m heap)
    (E : Extra j w (spareRows j.pl capacity) m) (F : Freed j w) (N : EndNeeds j lib S)
    (top : 40 ≤ w.a.top) (closed : w.st.conditions = [])
    (mode : j.pl.tap = 0 ∧ readLE m (j.pl.vm + 392) 8 ≠ 0 ∧ readLE m (j.pl.vm + 384) 8 = 0)
    (parsed : Spend.Parses script) (many : 1000 < rest.length)
    (rich : cost + (script.length * j.fee + spare) ≤ j.H.room m)
    (self : r 5 = j.pl.vm) (stack : r 2 = w.a.sp - word 256) (thread : r 27 = w.g) :
    CheckedArrives j.p ⟨btcdRV64EngineStepBase + word 814, r, heap⟩
      (Proceeds j (movedJob j arr text cap script main rows) w
        (w.start J (rest.map Item.bytes) 0 spare) link (spareRows j.pl capacity) script rest cost
        m) := by
  have old := Y.ready
  obtain ⟨same, frame, extra⟩ := Y.kept E F
  have more : j.extra (fun x => w.I x ∨ J x) heap :=
    j.steady _ _ _ _ extra fun x mem => ⟨.inl mem.1, rfl⟩
  have frames := Y.frames E F N.code top
  have own := Y.own
  have size62 : j.pl.count + 1 < 2 ^ 62 := by have := N.few; omega
  refine Stepping.arrives (tail (S := programs text cap script) (n := j.pl.count)
    (k := j.pl.count + 1) (table := arr) frames self stack thread Y.index Y.list.2
    ⟨size62, by omega⟩ Y.list.1 (N.version _ _ more) (fun i ge lt => by
      obtain rfl : i = j.pl.count := by omega
      exact Y.entry) (own _ (.head _)) (own _ (.tail _ (.head _))) Y.keeps)
    fun ⟨pc, r2, m2⟩ T => ?_
  have spent := T.spent frames own
  have hold := T.hold frames Y.keeps Y.hold
  have pc1 : pc = _ := T.pc
  rw [show btcdRV64ExecuteLoopBase + word 40 &&& ~~~1 = btcdRV64ExecuteLoopBase + word 40 by
    decide] at pc1
  subst pc1
  dsimp only at spent hold
  obtain ⟨same2, frame2, held, header⟩ := Y.later E F spent
  have total : GoSpent j.H w.a.sp
      (spareRows j.pl capacity ++ (j.pl.vm + 288, 24) :: turnWords j.pl) cost m m2 :=
    (Y.spent.trans ((advance_turn (last_advance spent)).wider
      (fun q one => List.mem_append_right _ (.tail _ one)) le_rfl)).weaken (by omega)
  have table : readLE m2 (j.pl.vm + 128) 8 = arr :=
    (T.low frames 128 (by decide)).trans Y.list.1
  have count : readLE m2 (j.pl.vm + 136) 8 = word (j.pl.count + 1) :=
    (T.low frames 136 (by decide)).trans Y.list.2
  have left : script.length * j.fee + spare ≤ j.H.room m2 := by
    have : j.H.room m ≤ j.H.room m2 + cost := total.grown.room
    omega
  by_cases none : script = []
  · have eq : nextIndex (programs text cap script) j.pl.count (j.pl.count + 1) =
        j.pl.count + 1 := ite_eq_left ⟨Nat.lt_succ_self _, none⟩
    rw [eq] at T
    exact ⟨_, .refl, total, Nat.le_trans (Nat.le_add_left _ _) left, .inl ⟨none,
      Y.rests E F spent ⟨rfl, T.stack, T.thread⟩
        ⟨T.reply.1.trans (ite_eq_right (Nat.lt_irrefl _)), T.reply.2⟩ hold size62 T.index count⟩⟩
  have eq : nextIndex (programs text cap script) j.pl.count (j.pl.count + 1) = j.pl.count :=
    ite_eq_right fun yes => none yes.2
  rw [eq] at T
  have lt : j.pl.count < j.pl.count + 1 := Nat.lt_succ_self _
  obtain ⟨owned, away⟩ := Y.table
  have extra2 : j.extra (headless j.pl.vm fun x => w.I x ∨ J x) m2 :=
    j.steady _ _ _ _ extra fun x mem => ⟨⟨.inl mem.1, mem.2⟩, same2 x (.inl mem.1)⟩
  have start : Primed ((movedJob j arr text cap script main rows).under 256)
      (w.start J (rest.map Item.bytes) 0 spare) m2 :=
    Primed.moved (j := j.under 256) old E F.guard total frame2
      (fun x new r mem => Y.clear x new r (mem.imp_right rest_cells)) closed
      ⟨Y.wide.1, by have := Y.wide.2; omega⟩ Y.lined (owned.after spent.grown) away header
      ⟨held.1, held.2.1, held.2.2.1, fun x mem => item_kept (held.2.2.2 x mem)
        fun _ one => ⟨.inl one.1, rfl⟩⟩ ⟨table, count⟩
      (Y.entry.kept fun y mem => ⟨mem, same2 y mem⟩) T.index
      ⟨(T.high frames 328 (by decide) (by decide)).trans Y.zeros.1,
        (T.high frames 376 (by decide) (by decide)).trans Y.zeros.2, T.separator⟩
      (T.token lt) parsed mode
      (j.steady _ _ _ _ extra2 fun x mem => ⟨mem.1, rfl⟩) left
  refine Stepping.arrives (recalls (j := movedJob j arr text cap script main rows)
    (w := w.start J (rest.map Item.bytes) 0 spare) (N.loop _ _ start.extra) start top hold T.stack
    T.thread (T.reply.1.trans (ite_eq_left lt)) T.reply.2)
    fun t ⟨call, mem⟩ => ⟨t, .refl, ?_⟩
  dsimp only [Proceeds]
  rw [mem]
  refine ⟨total, Nat.le_trans (Nat.le_add_left _ _) left, .inr ⟨none, call, {
    less := fun _ => And.left
    guard := F.guard.mono fun x mem => ⟨.inl mem.1, mem.2⟩
    header := start.header_owned
    extra := extra2
    stack := ⟨rest, rfl, held.1, held.2.1, held.2.2.1, fun x mem =>
      item_kept (held.2.2.2 x mem) fun x mem => ⟨⟨.inl mem.1, mem.2⟩, rfl⟩⟩
    many := by simpa [Turn.start, Script.ExecState.initial] using many
    size := Y.wide
    fresh := ⟨rfl, rfl⟩ }⟩⟩

end BtcLean.Impl.ISA.RV64.Loop
