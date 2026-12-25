import BtcLean.Impl.ISA.X86.LoopRestore
import BtcLean.Impl.ISA.X86.WitnessStartRun
import BtcLean.Impl.ISA.X86.WitnessTurnAsked

/-!
  # Step calls verifyWitnessProgram on x86-64

  Checked claims:
  * `starts`: if the program starts a script, then Step comes to the place where all
    cases of the end of a script meet. The script is on the new list of scripts, and
    its stack is on the main stack. Else the loop returns an error.
-/

namespace BtcLean.Impl.ISA.X86.WitnessTurn

open BtcLean.Impl.Btcd.RiscV (Memory Word readLE)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item Seen)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Loop
open BtcLean.Impl.ISA.X86.WitnessStart
  (Free Given Outcome Prices Setup Started Tools startCost start_run)

set_option maxRecDepth 65536

variable {j : Job} {lib : Library} {w : Turn} {m : Memory} {link : Word}
  {cost d f fee e turn pay copy i room : Nat} {s u : State} {v : View}
  {o : Nat → Word} {wit prog : Word} {items : List Item} {program : List UInt8}

/-- The words that verifyWitnessProgram reads. -/
def View.setup (v : View) : Setup where
  list := v.list
  count := v.count
  limit := v.limit
  index := v.index
  items := v.items
  data := v.data
  size := v.length
  room := v.room

/-- They are fields of the engine after the check of the output script. -/
theorem View.sets (zeros : v.ordinal = 0 ∧ v.counted = 0 ∧ v.number = 0) (main : Word) :
    ∀ q ∈ v.setup.fields main, q ∈ v.fields main := by
  obtain ⟨one, two, three⟩ := zeros
  unfold View.fields
  rw [one, two, three]
  iterate 15
    refine List.forall_mem_cons.mpr ⟨by simp only [setup, List.mem_cons, true_or, or_true], ?_⟩
  exact fun _ mem => absurd mem List.not_mem_nil

/-- The program has started its script. Step is at the place where all cases of the end
of a script meet. The memory was `m` at the end of the script before. -/
structure Begun (j : Job) (w : Turn) (v : View) (o : Nat → Word) (J : Word → Prop)
    (new : Word) (limit : Nat) (text : Word) (room : Nat) (script : List UInt8) (rest : List Item)
    (cost : Nat) (m : Memory) (t : State) : Prop where
  /-- The place in Step. -/
  run : Runs (step + word 1220) (w.a.sp - word 248) w.g t
  /-- The engine. -/
  self : t.regs 2 = j.pl.vm
  /-- The frames and the changes. -/
  between : Between j w (btcdAMD64ExecuteLoopBase + word 31) o v.setup.rows cost m t.mem
  /-- The script and its stack. -/
  started : Started j.p j.H w.I J j.pl.vm j.pl.main v.setup new limit text room script rest m
    t.mem
  /-- The words of the engine. -/
  engine : PayToHash.Engine j.p j.H ⟨w.a.sp - word 248, w.a.depth - 248, turnLayout.top⟩ w.I
    t.mem j.pl.vm j.pl.main (({ v.setup with
      list := new, count := v.count + 1, limit := limit, items := rest.length } :
        Setup).fields j.pl.main)

/-- From the entry of verifyWitnessProgram to the script of the program. The version is
zero. -/
theorem Asked.starts {m0 : Memory}
    (Y : Asked j w v v.setup.rows wit items.length room o cost m m0 u) (N : EndNeeds j lib d)
    (W : ∀ I m, j.extra I m → Tools j.p lib j.H f fee e turn I m) (Q : Prices j.H pay copy)
    (space : Spare j w v.limit m) (names : v.data = prog ∧ v.length = program.length ∧ v.number = 0)
    (V : WitnessInput j.p j.pl.vm i prog program wit items room w.I m)
    (deep : 744 + f ≤ j.need ∧ 392 + e ≤ j.need)
    (rich : startCost j.H pay copy ≤ j.H.room m0) (top : 64 ≤ w.a.top)
    (canonical : link.toNat < 2 ^ 47) (hold : Holding link j.pl.vm w.a.sp m) :
    Served j.p lib (fun t =>
      ((∀ script stack, ¬Starts program (sent items) script stack) ∧
        Over j w link v.setup.rows False m t) ∨
      ∃ J new limit text room script rest,
        Starts program (sent items) script (rest.map Item.bytes) ∧
        Begun j w v o J new limit text room script rest (cost + startCost j.H pay copy) m t)
      u := by
  obtain ⟨at1, ⟨t0, t3, t1, t7⟩, M, E, ⟨listed, count, index, ordinal, counted, small⟩, _⟩ := Y
  have h := M.ready
  have big : j.need + 256 ≤ w.a.depth := h.area.1
  have held : PayToHash.Tail.Held turnLayout j.pl.vm (stepSaved j.pl.vm
      (btcdAMD64ExecuteLoopBase + word 31) o) := held_turn
  have code := N.code _ _ h.extra
  have tools := W _ _ h.extra
  have user := tools.image.user
  obtain ⟨data, length, version⟩ := names
  obtain ⟨same, -⟩ := M.steady
  have T1 := V.steady fun x mem => ⟨mem, same x mem⟩
  have inner : 8 + (w.a.depth - 256) ≤ w.a.depth - 248 := by omega
  have tall : 40 ≤ 8 + turnLayout.top := by decide
  have hidden := at1.hidden M.kept.frame (by omega)
  have E1 :=
    (E.forget (View.sets ⟨ordinal, counted, version⟩ j.pl.main)).enter M.kept at1 inner tall
  have inside := M.kept.entered at1 (by omega)
  have G : Given j.p w.I u.mem wit v.setup program items := {
    space := by
      change (v.count = 2 ∧ v.limit = 2) ∨ (v.count < v.limit ∧ _)
      rw [count]
      exact space.space
    lined := by
      change v.list.toNat % 8 = 0
      rw [listed]
      exact space.table.1
    old := by
      change Span _ v.list (24 * v.count)
      rw [listed, count]
      exact space.records
    some' := by
      change v.data ≠ 0
      rw [data]
      exact T1.some.1
    size := ⟨length, T1.some.2⟩
    program := by
      change Span _ v.data _ ∧ Stored v.data _ _
      rw [data]
      exact ⟨T1.bytes.1, fun k lt => (inside.frame.same _ (T1.bytes.1.2 k lt).2).trans
        (V.bytes.2 k lt)⟩
    witness := V.witness.kept fun x mem => ⟨mem, inside.frame.same x mem⟩
    few := ⟨T1.few, small⟩ }
  have F : Free j.p j.H ⟨w.a.sp - word 248, w.a.depth - 248, turnLayout.top⟩ w.I j.pl.vm
      j.pl.main v.setup m0 := fun _ => M.frees top
  have room1 := hidden.grown.room
  refine (start_run (at1.enter M.kept.frame tools.code inner tall (by decide)) tools Q G E1
    (F.enter M.kept at1 inner tall) (by omega) ⟨t0, t3, t1, t7⟩ (by omega)).bind
      fun y ⟨back, effect, out⟩ => ?_
  change Served j.p lib _ y
  have ⟨_, b⟩ := Stage.settle (rs := v.setup.writes j.pl.vm j.pl.main) ⟨M.kept, .refl⟩ at1
    (by omega) effect (fun q mem => ⟨q, mem, .refl q⟩) (fun q mem => by
      rcases List.mem_append.mp mem with mem | mem
      · exact (F q mem).1
      rcases List.mem_append.mp mem with mem | mem
      · exact E.own q mem
      · obtain rfl := List.mem_singleton.mp mem
        exact E.table) (held.away (by decide)) (held.under (by decide))
  have M1 := M.went b
  rw [Nat.zero_add] at M1
  have at_ := at1.back back
  rcases out with ⟨bad, none⟩ | ⟨nil, J, new, limit, text, room, script, rest, starts, S⟩
  · exact (M1.breaks N.toTurnCode top canonical hold (.inr rfl) at_ bad).mono
      fun t broke => .inl ⟨none, broke⟩
  have E2 := (E.forget (F := []) nofun).after b.effect nofun
  refine .block (passes held M1.kept code.step user at_ nil) fun z ⟨run, self, mem⟩ =>
    .done (.inr ⟨J, new, limit, text, room, script, rest, starts, run, self, ?_, ?_, ?_⟩)
  · rwa [mem]
  · rw [mem]
    exact { S with
      fresh := fun x mem => ⟨(S.fresh x mem).1, (S.fresh x mem).2.imp_left fun free was =>
        free (hidden.grown.live _ (M.spent.grown.live _ was))⟩ }
  · rw [mem]
    exact { E2 with fields := S.fields, inside := by simp }

end BtcLean.Impl.ISA.X86.WitnessTurn
