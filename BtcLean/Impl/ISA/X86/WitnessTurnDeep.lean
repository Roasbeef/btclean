import BtcLean.Impl.ISA.X86.LoopHeadless
import BtcLean.Impl.ISA.X86.WitnessStartDeepRun
import BtcLean.Impl.ISA.X86.WitnessTurnStart

/-!
  # Step refuses a witness with more than 1,000 items on x86-64

  The table of the main stack has 1,003 rows. If verifyWitnessProgram puts more items on this
  stack, then it writes the header of the stack, which is an input for all other steps of the
  loop. If the program starts no script, then the loop ends here with an error, so no other step
  needs this header.

  Checked claim: `Asked.refuses`: for more than 1,000 witness items and a program that starts no
  script, the loop returns an error.
-/

namespace BtcLean.Impl.ISA.X86.WitnessTurn

open BtcLean.Impl.Btcd.RiscV (Memory Word readLE)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item Seen)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Loop
open BtcLean.Impl.ISA.X86.PayToHash (RowPrice)
open BtcLean.Impl.ISA.X86.WitnessStart (Free Prices Tools deepCost startCost start_deep)

set_option maxRecDepth 65536

variable {j : Job} {lib : Library} {w w' : Turn} {m m0 heap : Memory} {link wit prog : Word}
  {cost d f fee e turn pay copy i room need spent : Nat} {u : State} {v : View} {o : Nat → Word}
  {items : List Item} {program : List UInt8}

/-- What the loop needs for a witness with too many items for the table of the main stack. The
inputs of verifyWitnessProgram lie outside the header of this stack. The runtime calls get `f`
bytes of the stack, and `copy` bounds the heap for the items. -/
structure Deep (j : Job) (lib : Library) (w : Turn) (i : Nat) (prog : Word) (program : List UInt8)
    (wit : Word) (items : List Item) (room f copy : Nat) (m : Memory) : Prop where
  /-- The premises of the proofs do not need the header. -/
  extra : ∀ I m, j.extra I m → j.extra (headless j.pl.vm I) m
  /-- The bound of the stack in the goroutine is no part of it. -/
  guard : Span (headless j.pl.vm w.I) (w.g + 16) 8
  /-- Neither is the list of scripts. -/
  records : Span (Seen j.p (headless j.pl.vm w.I)) j.pl.table (24 * j.pl.count)
  /-- Neither are the transaction, the witness and the program. -/
  input : WitnessHeld j.p j.pl.vm i prog program wit items room (headless j.pl.vm w.I) m
  /-- The runtime can move the table of the stack. -/
  grows : GrowsRows j.p lib j.H f
  /-- The heap for the longer table and for the copy of the stack. -/
  price : ∃ rate, RowPrice j.H rate ∧
    3 * (items.length - 1) * rate + j.H.charge (24 * (items.length - 1)) ≤ copy

/-- These facts survive the run of a script. -/
theorem Deep.went (D : Deep j lib w i prog program wit items room f copy m)
    (h : Ready (j.under need) w m) (went : Went (j.under need) w w' cost m heap) :
    Deep j lib w' i prog program wit items room f copy heap := by
  have more : ∀ x, headless j.pl.vm w.I x → headless j.pl.vm w'.I x := fun x mem =>
    ⟨(went.inputs x).mpr (.inl mem.1), mem.2⟩
  exact { D with
    guard := by
      rw [went.same.2.1]
      exact D.guard.mono more
    records := D.records.mono fun x s => ⟨s.1, more x s.2⟩
    input := D.input.steady fun x mem =>
      ⟨more x mem, (h.stretch (loop_stretch went.spent)).1 x mem.1⟩ }

/-- From the entry of verifyWitnessProgram to the error of the loop. The version is zero. -/
theorem Asked.refuses (Y : Asked j w v v.setup.rows wit items.length room o cost m m0 u)
    (N : EndNeeds j lib d) (W : ∀ I m, j.extra I m → Tools j.p lib j.H f fee e turn I m)
    (Q : Prices j.H pay copy) (space : Spare j w v.limit m)
    (names : v.data = prog ∧ v.length = program.length ∧ v.number = 0)
    (D : Deep j lib w i prog program wit items room f copy m) (many : 1000 < items.length)
    (deep : 744 + f ≤ j.need ∧ 392 + e ≤ j.need)
    (rich : startCost j.H pay copy ≤ j.H.room m0) (top : 64 ≤ w.a.top)
    (canonical : link.toNat < 2 ^ 47) (hold : Holding link j.pl.vm w.a.sp m)
    (none : ∀ script stack, ¬Starts program (sent items) script stack) :
    Served j.p lib (Over j w link ((j.pl.vm + 288, 24) :: v.setup.rows) False m) u := by
  have h := Y.between.ready
  have big : j.need + 256 ≤ w.a.depth := h.area.1
  have sub : ∀ x, headless j.pl.vm w.I x → w.I x := fun _ => And.left
  have G := Y.given (fun x mem => (Y.between.kept.entered Y.enters (by omega)).frame.same x mem.1)
    ⟨names.1, names.2.1⟩ space D.records D.input
  obtain ⟨at1, ⟨t0, t3, t1, t7⟩, M, E, ⟨_, _, _, ordinal, counted, _⟩, _⟩ := Y
  have e0 : Engine j.p w.I j.ctx j.pl m := h.holds.engine
  have held : PayToHash.Tail.Held turnLayout j.pl.vm (stepSaved j.pl.vm
      (btcdAMD64ExecuteLoopBase + word 31) o) := held_turn
  have extra := D.extra _ _ h.extra
  have tools := W _ _ extra
  obtain ⟨same, frame⟩ := M.steady
  have K := kept_fewer M.kept sub D.guard
  have inner : 8 + (w.a.depth - 256) ≤ w.a.depth - 248 := by omega
  have tall : 40 ≤ 8 + turnLayout.top := by decide
  have hidden := at1.hidden K.frame (by omega)
  have E0 := engine_fewer E sub
  have E1 := (E0.forget (View.sets ⟨ordinal, counted, names.2.2⟩ j.pl.main)).enter K at1 inner tall
  have F0 : Free j.p j.H ⟨w.a.sp - word 248, w.a.depth - 248, turnLayout.top⟩ w.I j.pl.vm
      j.pl.main v.setup m0 := fun _ => M.frees top
  have F := free_fewer F0 sub
  have own := header_owned E e0.write
  have inside := K.entered at1 (by omega)
  have own1 : GoOwned j.p j.H ⟨u.regs 4, w.a.depth - 256, 40⟩ (headless j.pl.vm w.I)
      (j.pl.vm + 288) 24 u.mem := by
    rw [← PayToHash.area_enter (depth := w.a.depth - 248) (slots := turnLayout.top) at1]
    exact (own.after inside.effect.grown).callee inside.frame inner tall
  have room1 := hidden.grown.room
  obtain ⟨rate, price, copies⟩ := D.price
  have mine : ∀ q ∈ v.setup.deepWrites j.pl.vm j.pl.main, GoOwned j.p j.H
      ⟨w.a.sp - word 248, w.a.depth - 248, turnLayout.top⟩ (headless j.pl.vm w.I) q.1 q.2 m0 := by
    intro q mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact own
    rcases List.mem_append.mp mem with mem | mem
    · exact (F q mem).1
    rcases List.mem_append.mp mem with mem | mem
    · exact E0.own q mem
    · obtain rfl := List.mem_singleton.mp mem
      exact E0.table
  refine (start_deep (at1.enter K.frame tools.code inner tall (by decide)) tools Q.message D.grows
    price G many E1 (F.enter K at1 inner tall) own1 (by omega) ⟨t0, t3, t1, t7⟩
    (by unfold deepCost; unfold startCost at rich; omega) none).bind
      fun y ⟨back, effect, bad⟩ => ?_
  change Served j.p lib _ y
  have ⟨_, b⟩ := Stage.settle (rs := v.setup.deepWrites j.pl.vm j.pl.main) ⟨K, .refl⟩ at1
    (by omega) effect (fun q mem => ⟨q, mem, .refl q⟩) mine (held.away (by decide))
    (held.under (by decide))
  have thin : GoFrame j.p j.H w.a w.g (headless j.pl.vm w.I) m0 m0 := frame.fewer sub D.guard
  have second := narrow thin (by omega) b.effect K.holds b.kept.holds
  have away : ∀ x, headless j.pl.vm w.I x → Outside (v.setup.deepWrites j.pl.vm j.pl.main) x :=
    fun x mem r one => (mine r one).apart x mem
  have same2 : ∀ x, headless j.pl.vm w.I x → y.mem x = m x := fun x mem =>
    ((second.frame thin away).same x mem).trans (same x mem.1)
  have slot : readLE y.mem (w.a.sp + word 32) 8 = link := by
    refine Eq.trans ?_ ((M.slot (off := 32) (by decide) (by omega)).trans hold.1)
    rw [show w.a.sp + word 32 = w.a.sp - word 248 + word 280 by simp only [word]; bv_omega]
    exact (b.kept.holds (280, 8, o 2) (by simp)).trans (K.holds (280, 8, o 2) (by simp)).symm
  refine (returns_error (w := w) N.toTurnCode extra
    (j.steady _ _ _ _ extra fun x mem => ⟨mem, same2 x mem⟩) b.kept frame.held top canonical
    slot (.inr rfl) (at1.back back) bad).mono fun t ⟨run, r0, mem⟩ =>
      ⟨run, iff_of_false r0 id, ?_⟩
  rw [mem]
  refine ⟨_, (M.wide.wider (fun r mem => ?_) le_rfl).trans
    (second.wider (fun r mem => ?_) le_rfl)⟩
  · rcases List.mem_append.mp mem with mem | mem
    · exact .tail _ (List.mem_append_left _ mem)
    · exact .tail _ (List.mem_append_right _ (.tail _ mem))
  rcases List.mem_cons.mp mem with rfl | mem
  · exact .head _
  rcases List.mem_append.mp mem with mem | mem
  · exact .tail _ (List.mem_append_left _ mem)
  refine .tail _ (List.mem_append_right _ (.tail _ (turn_words ?_)))
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with (rfl | rfl | rfl | rfl | rfl) | rfl <;> simp [turnWords, M.rows]

end BtcLean.Impl.ISA.X86.WitnessTurn
