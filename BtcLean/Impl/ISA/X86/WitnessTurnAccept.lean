import BtcLean.Impl.ISA.LoopLaterInput
import BtcLean.Impl.ISA.LoopLaterRule
import BtcLean.Impl.ISA.X86.WitnessAcceptRuns
import BtcLean.Impl.ISA.X86.WitnessTurnBegins

/-!
  # Step after a witness program of a later version on x86-64

  Checked claims:
  * `Asked.accepts`: verifyWitnessProgram returns nil, and the main stack is the same.
  * `Resting.halts`: this was the last script, so the engine is done.
-/

namespace BtcLean.Impl.ISA.X86.WitnessTurn

open BtcLean.Impl.Btcd.RiscV (Memory Word readLE)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Loop
open BtcLean.Impl.ISA.X86.WitnessStart (Later Tools accept_run laterFields)

set_option maxRecDepth 65536

variable {j : Job} {lib : Library} {w : Turn} {m m0 : Memory} {link wit prog mark : Word}
  {cost d f fee e turn i n count room : Nat} {s u : State} {v : View} {o : Nat → Word}
  {program : List UInt8} {ex : List (Word × Nat)} {nested : Bool} {rest : List Item}

/-- Step is at the place where all cases of the end of a script meet. The engine and its main
stack are the same as before the call. The memory was `m` at the end of the script. -/
structure Resting (j : Job) (w : Turn) (v : View) (o : Nat → Word) (ex : List (Word × Nat))
    (cost : Nat) (m : Memory) (t : State) : Prop where
  /-- The place in Step. -/
  run : Runs (step + word 1220) (w.a.sp - word 248) w.g t
  /-- The engine. -/
  self : t.regs 2 = j.pl.vm
  /-- The frames and the changes. -/
  between : Between j w (btcdAMD64ExecuteLoopBase + word 31) o ex cost m t.mem
  /-- The words of the engine. -/
  engine : PayToHash.Engine j.p j.H ⟨w.a.sp - word 248, w.a.depth - 248, turnLayout.top⟩ w.I
    t.mem j.pl.vm j.pl.main (v.fields j.pl.main)
  /-- The main stack. -/
  below : Below j w v t.mem

/-- The main stack is the same after steps that write only the frame. -/
theorem stack_kept {p : Permissions} {H : GoHeap} {L : Layout} {sp g vm main : Word}
    {depth cost : Nat} {I : Word → Prop} {start m heap : Memory} {l F : Segwit.Fields}
    (E : PayToHash.Engine p H ⟨sp, depth, L.top⟩ I m vm main F)
    (k : Kept p H L sp g depth I start m l cost heap) (same : ∀ x, I x → heap x = m x)
    (st : Stacked p I m (vm + 296) main 1003 rest) :
    Stacked p I heap (vm + 296) main 1003 rest := by
  refine ⟨(k.word (E.source 296 8 (by decide))).trans st.1, st.2.1,
    st.2.2.1.kept fun off n fits => k.load (.owned E.table) off n (by have := st.2.1; omega),
    fun x mem => item_kept (st.2.2.2 x mem) fun x mem => ⟨mem, same x mem⟩⟩

/-- From the entry of verifyWitnessProgram for a program of a later version. -/
theorem Asked.accepts (Y : Asked j w v ex wit count room o cost m m0 u) (N : EndNeeds j lib d)
    (W : ∀ I m, j.extra I m → Tools j.p lib j.H f fee e turn I m)
    (names : v.data = prog ∧ v.length = program.length ∧ v.number = word n)
    (A : LaterInput j.p j.pl.vm i prog program n wit count room w.I m)
    (U : Unstarted j.ctx.flags n program nested) (small : n ≤ 16 ∧ program.length ≤ 40)
    (marked : readLE m (j.pl.vm + 82) 1 = if nested then 1 else 0)
    (one : w.st.stack.tail = [[UInt8.ofNat n]]) (deep : 440 + f ≤ j.need)
    (rich : 2 * j.H.charge 24 ≤ j.H.room m0) :
    Served j.p lib (Resting j w v o ex (cost + 2 * j.H.charge 24) m) u := by
  obtain ⟨at1, ⟨t0, t3, t1, t7⟩, M, E, known, below⟩ := Y
  have h := M.ready
  have big : j.need + 256 ≤ w.a.depth := h.area.1
  have e0 : Engine j.p w.I j.ctx j.pl m := h.holds.engine
  have held : PayToHash.Tail.Held turnLayout j.pl.vm (stepSaved j.pl.vm
      (btcdAMD64ExecuteLoopBase + word 31) o) := held_turn
  have code := N.code _ _ h.extra
  have tools := W _ _ h.extra
  have user := tools.image.user
  obtain ⟨data, length, version⟩ := names
  obtain ⟨same, -⟩ := M.steady
  have inner : 8 + (w.a.depth - 256) ≤ w.a.depth - 248 := by omega
  have tall : 40 ≤ 8 + turnLayout.top := by decide
  have hidden := at1.hidden M.kept.frame (by omega)
  have inside := M.kept.entered at1 (by omega)
  obtain ⟨rest, tail, size, stacked⟩ := below
  obtain ⟨x, rfl, bytes⟩ : ∃ x, rest = [x] ∧ x.bytes = [UInt8.ofNat n] := by
    rw [one] at tail
    match rest with
    | [] => cases tail
    | [x] => exact ⟨x, rfl, (List.cons.inj tail).1.symm⟩
    | _ :: _ :: _ => cases (List.cons.inj tail).2
  have words : ∀ q ∈ laterFields v.flags v.mark j.pl.main prog program.length n,
      q ∈ v.fields j.pl.main := by
    simp only [laterFields, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
      and_true]
    simp [View.fields, data, length, version, size]
  have flags : v.flags = Spend.flagWord j.ctx.flags := by
    have now : readLE m0 (j.pl.vm + word 0) 4 = v.flags := E.holds (0, 4, v.flags) (.head _)
    rw [show j.pl.vm + word 0 = j.pl.vm from BitVec.add_zero _] at now
    rw [← now, ← e0.flags]
    exact read_first (n := 128) (fun y hit => by
      obtain ⟨o, lt, rfl⟩ := hit.offset
      exact same _ ((e0.fixed (j.pl.vm, 128) (.head _)).2 o lt)) (by have := e0.read.1; omega)
      (by decide)
  have marks : v.mark = if nested then 1 else 0 := by
    have now : readLE m0 (j.pl.vm + word 82) 1 = v.mark := E.holds (82, 1, v.mark) (by simp)
    rw [← now, ← marked]
    exact Taproot.read_kept same ((e0.fixed (j.pl.vm, 128) (.head _)).field 82 1
      (show 82 + 1 ≤ 128 by decide))
  have bits := later_flags j.ctx.flags
  have E1 := (E.forget words).enter M.kept at1 inner tall
  have true_ : ∀ k : Nat, k ≤ 16 → k ≠ 0 → UInt8.ofNat k ≠ 0 ∧ UInt8.ofNat k ≠ 0x80 := by
    decide +kernel
  have there := stack_kept E (M.kept.rebase.entered at1 (by omega))
    (fun x mem => (inside.frame.same x mem).trans (same x mem).symm) stacked
  have L : Later j.p w.I u.mem j.pl.main prog v.flags v.mark program.length n x := {
    small := ⟨⟨U.1, by omega⟩, by omega⟩
    marked := by
      rw [marks]
      cases nested
      · exact .inl rfl
      · exact .inr rfl
    allowed := flags ▸ bits.1
    quiet := fun one size zero => by
      rw [flags]
      refine bits.2 (U.2 one size ?_)
      cases nested
      · rfl
      · rw [marks] at zero
        exact absurd zero (by decide)
    program := A.program
    rows := there.2.2.1
    item := there.2.2.2 x (.head _)
    one := ⟨_, bytes, true_ n small.1 U.1⟩ }
  have room1 := hidden.grown.room
  refine (accept_run (at1.enter M.kept.frame tools.code inner tall (by decide)) tools E1 L
    (by omega) ⟨t0, t3, t1, t7⟩ (by omega)).bind fun y ⟨⟨back, effect⟩, nil⟩ => ?_
  change Served j.p lib _ y
  have ⟨_, b⟩ := Stage.settle (rs := []) ⟨M.kept, .refl⟩ at1 (by omega) effect
    (fun _ mem => absurd mem List.not_mem_nil) (fun _ mem => absurd mem List.not_mem_nil)
    (held.away (by decide)) (held.under (by decide))
  have M1 := M.went (b.widen (qs := ex ++ PayToHash.engineWrites j.pl.vm j.pl.main)
    fun _ mem => absurd mem List.not_mem_nil)
  rw [show cost + (0 + (j.H.charge 24 + j.H.charge 24)) = cost + 2 * j.H.charge 24 by omega] at M1
  have k : Kept j.p j.H turnLayout (w.a.sp - word 248) w.g (w.a.depth - 248) w.I m m0 _ _ y.mem :=
    { b.kept with effect := b.effect }
  have at_ := at1.back back
  refine .block (passes held M1.kept code.step user at_ nil) fun z ⟨run, self, mem⟩ =>
    .done ⟨run, self, ?_, ?_, ?_⟩
  · rwa [mem]
  · rw [mem]
    exact E.kept k
  · rw [mem]
    exact ⟨[x], one.trans (by simp [bytes]), size, stack_kept E k
      (fun x mem => (M1.steady.1 x mem).trans (same x mem).symm) stacked⟩

/-- There is no other script, so Step reports that the engine is done. -/
theorem Resting.halts (R : Resting j w v (outer m (w.a.sp - word 248)) ex cost m s)
    (N : EndNeeds j lib d) (known : v.list = j.pl.table ∧ v.count = j.pl.count ∧
      v.index = j.pl.count ∧ v.ordinal = 0 ∧ v.counted = 0 ∧ v.items ≤ 1000)
    (small : j.pl.count ≤ 3) (hold : Holding link j.pl.vm w.a.sp m) :
    CheckedArrives j.p s fun t => ∃ rest, w.st.stack.tail = rest.map Item.bytes ∧
      Halted j w link ex rest m t ∧ GoSpent j.H w.a.sp (ex ++ turnWords j.pl) cost m t.mem := by
  obtain ⟨run, self, M, E, rest, left, size, stacked⟩ := R
  obtain ⟨list, count, index, ordinal, counted, few⟩ := known
  have h := M.ready
  have big : j.need + 256 ≤ w.a.depth := h.area.1
  have enough := N.deep
  have e0 : Engine j.p w.I j.ctx j.pl m := h.holds.engine
  have user := (N.clear _ _ h.extra).needs.slices.user
  have code := N.code _ _ h.extra
  have board := board (n := j.pl.count) (k := j.pl.count) (table := j.pl.table) E e0.write
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
        simp [View.fields, list, count, index, ordinal, counted])
  refine arrives_mono (tail (S := fun _ => ([], 0, 0)) code.step code.tables user
    M.steady.2.rebase (by omega) M.kept board run self (by omega) (by decide)
    fun i le lt => absurd lt (by omega)) fun t T => ?_
  rw [show nextIndex (fun _ => ([], 0, 0)) j.pl.count j.pl.count = j.pl.count from
    ite_eq_right fun yes => absurd yes.1 (Nat.lt_irrefl _)] at T
  obtain ⟨frame, clear⟩ := M.joined (J := fun _ => False) nofun
  have total := M.spent.trans ((advance_turn (switch_advance T.spent)).wider
    (qs := ex ++ turnWords j.pl) (fun _ => List.mem_append_right _) le_rfl)
  obtain ⟨-, items, list'⟩ := h.switched M.spent.grown frame clear T.spent
  exact ⟨rest, left, ⟨T.run,
    ⟨T.reply.1.trans (ite_eq_right (Nat.lt_irrefl _)), T.reply.2⟩, T.holding hold, h.toPrimed,
    M.free,
    ⟨_, total⟩, ⟨_, _, T.index, list'.2.1.trans (count ▸ E.holds (136, 8, word v.count) (by simp)),
      le_rfl, by omega⟩, items rest (M.rows.symm ▸ stacked)⟩, total⟩

end BtcLean.Impl.ISA.X86.WitnessTurn
