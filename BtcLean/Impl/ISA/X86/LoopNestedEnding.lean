import BtcLean.Impl.ISA.LoopNestedProgram
import BtcLean.Impl.ISA.X86.LoopEnding
import BtcLean.Impl.ISA.X86.LoopProgramExit
import BtcLean.Impl.ISA.X86.LoopRedeems

/-!
  # The end of a P2SH input with a witness program on x86-64

  The redeem script leaves a version-zero witness program. Then the loop checks the
  witness and runs the witness script, which is the fourth script of the engine.

  Checked claims:
  * The loop returns the verdict of the rule on the program and the witness.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (Memory Word readLE)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.PayToHash (RowPrice)
open BtcLean.Script (witnessProgram?)

set_option maxRecDepth 65536

variable {j : Job} {lib : Library} {S : Scripts} {w : Turn} {m heap : Memory} {t : State}
  {link prog wit new text : Word} {program redeem script : List UInt8} {items : List Item}
  {ex : List (Word × Nat)} {good : Prop} {i room d e k fee c cap f h pays turn pay copy cost spare :
  Nat}

/-- The engine holds a version-zero program and the witness of the input `i`. More than 1,000 items
do not fit in the table of the main stack, so then the inputs must be apart from its header. The
goroutine is `g`. -/
def Waits (j : Job) (i : Nat) (prog : Word) (program : List UInt8) (wit : Word)
    (items : List Item) (room : Nat) (g : Word) (I : Word → Prop) (m : Memory) : Prop :=
  WitnessHeld j.p j.pl.vm i prog program wit items room I m ∧
    Programs j.pl.vm prog program.length m ∧ (1000 < items.length →
      Span (headless j.pl.vm I) (g + 16) 8 ∧
        WitnessHeld j.p j.pl.vm i prog program wit items room (headless j.pl.vm I) m)

/-- These facts need only the inputs and the last fields of the engine. -/
theorem Waits.steady {g : Word} {I J : Word → Prop}
    (h : Waits j i prog program wit items room g I m) (fits : j.pl.vm.toNat + 440 ≤ 2 ^ 64)
    (same : ∀ x, I x → J x ∧ heap x = m x)
    (last : ∀ x, Hits (j.pl.vm + 384, 48) x → heap x = m x) :
    Waits j i prog program wit items room g J heap := by
  have more : ∀ x, headless j.pl.vm I x → headless j.pl.vm J x ∧ heap x = m x := fun x mem =>
    ⟨⟨(same x mem.1).1, mem.2⟩, (same x mem.1).2⟩
  exact ⟨h.1.steady same, h.2.1.kept fits last, fun many =>
    ⟨(h.2.2 many).1.mono fun x mem => (more x mem).1, (h.2.2 many).2.steady more⟩⟩

/-- The new list of scripts was free at the end of the output script, so its last row
is no change since then. -/
theorem Over.redeemed {stack : List (List UInt8)}
    (h : Over (j.relist new 3 2 text cap script) (w.start (Hits (new, 72)) stack 0 spare) link
      (ex ++ spareRows (j.relist new 3 2 text cap script).pl 4) good heap t)
    (free : ∀ i < 96, ¬j.H.live m (new + word i))
    (turn : GoSpent j.H w.a.sp (turnWords j.pl) cost m heap) : Over j w link ex good m t := by
  obtain ⟨more, spent⟩ := h.spent
  refine ⟨h.run, h.verdict, cost + more, turn.grown.trans spent.grown, fun y safe away => ?_⟩
  refine (spent.kept y (safe.grown turn.grown) fun r mem => ?_).trans
    (turn.kept y safe fun r mem => away r (List.mem_append_right _ (.tail _ (turn_stretch mem))))
  rcases List.mem_append.mp mem with row | mem
  · rcases List.mem_append.mp row with mem | row
    · exact away r (List.mem_append_left _ mem)
    rw [redeem_row] at row
    obtain rfl := List.mem_singleton.mp row
    by_contra! inside
    obtain ⟨i, lt, rfl⟩ := Hits.offset (r := (new + word 72, 24)) inside
    refine free (72 + i) (by dsimp only at lt; omega) ?_
    rw [word, BitVec.ofNat_add, ← BitVec.add_assoc]
    exact safe.live
  · exact away r (List.mem_append_right _ mem)

/-- The redeem script leaves the program, and the witness decides. -/
theorem program_ends (N : RedeemNeeds j lib d e k fee c S)
    (Q : ∀ table text cap script,
      ProgramNeeds (j.relist table 3 2 text cap script) lib d k f h pays turn pay copy)
    (found : witnessProgram? redeem = some (0, program))
    (extra : ∀ I m, j.extra I m → j.extra (headless j.pl.vm I) m)
    (small : ∀ script stack, Starts program (sent items) script stack → stack.length ≤ 1000)
    (many : 1000 < items.length → GrowsRows j.p lib j.H f ∧ ∃ rate, RowPrice j.H rate ∧
      3 * (items.length - 1) * rate + j.H.charge (24 * (items.length - 1)) ≤ copy) :
    Ending j lib S [(j.pl.vm + 288, 24)] (programBudget j pay copy)
      (Waits j i prog program wit items room)
      (fun stack => stack = [redeem])
      (RunsProgram j.ctx program (items.map Item.bytes).reverse) where
  steady fits _ _ _ _ _ facts same last := facts.steady fits same last
  quiet _ _ _ _ := .inr ⟨scriptHash_bare N.lock, fun stack eq x mem => by
    rw [eq] at mem
    exact List.mem_singleton.mp mem ▸ program_bare found⟩
  parses _ _ := runsProgram_parses
  exits {w link new x rest m t} same short valid top canonical facts more := by
    replace same : x.bytes = redeem := (List.cons.inj same).1
    have filled : x.bytes ≠ [] := by
      rw [same, (program_shape found).1]
      exact List.cons_ne_nil _ _
    have ready := more.ready
    obtain ⟨cost, spent⟩ := more.spent
    rcases more.place with ⟨none, _⟩ | ⟨_, round, spares⟩
    · exact absurd none filled
    have kept : Waits j i prog program wit items room w.g (fun y => w.I y ∨ Hits (new, 72) y)
        t.mem :=
      facts.steady ready.holds.engine.read.1 (fun y mem =>
        ⟨.inl mem, (ready.stretch (turn_spent spent)).1 y mem⟩) (ready.turn_kept spent).2
    have T := N.turn.toEndNeeds
    have away : ∀ i < 72, ¬Hits (j.pl.vm + 288, 24) (new + word i) := fun i lt hit => by
      obtain ⟨o, less, eq⟩ := hit.offset
      have live := ((ready.holds.engine_safe ready.frame).field 288 24 (by decide)).2 o less
      exact more.free i (by omega) (eq ▸ live.live)
    refine (program_runs (j := j.relist new 3 2 x.ptr x.cap x.bytes)
      (w := w.start (Hits (new, 72)) (rest.map Item.bytes) 0 (programBudget j pay copy))
      (N.redeem new x.ptr x.cap x.bytes more.lined short valid)
      ⟨⟨T.code, T.loop, T.clear, T.error, T.deep⟩, T.version, T.base, T.rows⟩ (Q _ _ _ _)
      ⟨⟨kept.1, kept.2.1, spares⟩, small, fun big => ?_⟩ round (List.length_pos_iff.mpr filled)
      top canonical le_rfl).mono fun u L => Over.redeemed (j := j.script S 1)
        (ex := [(j.pl.vm + 288, 24)]) L more.free spent
    obtain ⟨grows, price⟩ := many big
    exact {
      extra := extra
      guard := (kept.2.2 big).1
      records := ⟨spares.records.1, fun i lt =>
        ⟨(spares.records.2 i lt).1, (spares.records.2 i lt).2, away i lt⟩⟩
      input := (kept.2.2 big).2
      grows := grows
      price := price }

end BtcLean.Impl.ISA.X86.Loop
