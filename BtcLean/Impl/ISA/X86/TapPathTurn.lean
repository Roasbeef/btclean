import BtcLean.Impl.ISA.X86.KeyPathMarked
import BtcLean.Impl.ISA.X86.TapPathCheck
import BtcLean.Impl.ISA.X86.WitnessTurnAsked

/-!
  # Step gets the verdict for a Taproot witness on x86-64

  At the end of an output script with a version-one program Step calls
  verifyWitnessProgram. The verdict of this call can come from the key path or
  from the script path.

  Checked claims:
  * If the verdict is an error, the loop returns an error.
  * Else Step goes on as after every script. The engine then holds the Taproot
    data with the mark that the spend succeeds.
-/

namespace BtcLean.Impl.ISA.X86.WitnessTap

open BtcLean.Impl.Btcd.RiscV (DisjointRead Memory Word readLE)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.Spend (TxRead.entry)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Loop
open BtcLean.Impl.ISA.X86.WitnessKeyPath (Marked Seat Tapped tap_own turn_read)
open BtcLean.Impl.ISA.X86.WitnessTurn (Asked View board passes)
open BtcLean.Script (SpendContext)
open BtcLean.Script.Taproot (annex?)

set_option maxRecDepth 65536

variable {j : Job} {lib : Library} {w : Turn} {m m0 : Memory} {link wit prog : Word}
  {cost d i room need low price : Nat} {S : Scripts} {s u : State} {v : View} {items : List Item}
  {key : List UInt8} {V : Prop}

/-- From the entry of verifyWitnessProgram to its verdict. -/
theorem _root_.BtcLean.Impl.ISA.X86.WitnessTurn.Asked.taps
    (Y : Asked j w v [] wit items.length room (outer m (w.a.sp - word 248)) cost m m0 u)
    (N : TurnNeeds j lib d S)
    (G : TapGiven j.p lib j.H j.pl.vm i prog wit key items need room low price V w.I m)
    (code : ∀ I m, j.extra I m →
      Linked j.p I m (btcdAMD64VerifyWitnessProgramBase, btcdAMD64VerifyWitnessProgram))
    (two : j.pl.count = 2) (start : s.mem = m) (rich : low ≤ j.H.room m0 ∧ price ≤ j.H.room m0)
    (deep : 40 ≤ need ∧ need ≤ j.need) (top : 64 ≤ w.a.top) (canonical : link.toNat < 2 ^ 47)
    (hold : Holding link j.pl.vm w.a.sp m) :
    Served j.p lib (fun t => (¬V ∧ Broke j w link s t) ∨
      (V ∧ ∃ obj, Marked j w obj (cost + price) m t)) u := by
  obtain ⟨at1, args, M, E, ⟨listed, count, index, ordinal, counted, small⟩, _⟩ := Y
  have h := M.ready
  have big : j.need + 256 ≤ w.a.depth := h.area.1
  have e0 : Engine j.p w.I j.ctx j.pl m := h.holds.engine
  have held : PayToHash.Tail.Held turnLayout j.pl.vm (stepSaved j.pl.vm
      (btcdAMD64ExecuteLoopBase + word 31) (outer m (w.a.sp - word 248))) := held_turn
  have step := N.code _ _ h.extra
  have user := (N.clear _ _ h.extra).needs.slices.user
  obtain ⟨same0, frame0⟩ := M.steady
  have hidden := at1.hidden M.kept.frame (by omega)
  have inside := M.kept.entered at1 (by omega)
  have same : ∀ x, w.I x → u.mem x = m x := inside.frame.same
  -- The engine at the entry of the call.
  have words (off : Nat) (one : off = 384 ∨ off = 392 ∨ off = 400 ∨ off = 408) :
      readLE u.mem (j.pl.vm + word off) 8 = readLE m (j.pl.vm + word off) 8 := by
    refine Eq.trans ?_ (turn_read h M.spent off (by omega))
    have part := (E.source off 8 (by omega)).2.1
    exact hidden.read part nofun
  have seat0 : Seat j.p j.H ⟨w.a.sp - word 248, w.a.depth - 248, turnLayout.top⟩ w.I j.pl.vm m0 :=
    ⟨E.whole.1, e0.write, E.whole.2.1, E.whole.2.2, (tap_own h).apart⟩
  have tap0 := seat0.slot
  have sp : u.regs 4 = w.a.sp - word 248 - word 8 := at1.1.stack
  have seat : Seat j.p j.H ⟨u.regs 4, w.a.depth - 256, 40⟩ w.I j.pl.vm u.mem := by
    rw [sp]
    exact (seat0.callee M.kept.frame (k := 8) (d := w.a.depth - 256) (top := 40)
      (by dsimp only; omega) (show 40 ≤ 8 + turnLayout.top by decide)).after hidden.grown
  have room1 := hidden.grown.room
  refine (G.decides w.I (w.a.depth - 256) _ u (fun x mem => ⟨mem, same x mem⟩) words
    (at1.enter M.kept.frame (code _ _ h.extra) (d := w.a.depth - 256) (by omega) (by decide)
      (by decide)) (by omega) seat args (by omega) (by omega)).bind
    fun y ⟨back, effect, verdict, passed⟩ => ?_
  change Served j.p lib _ y
  have ⟨_, b⟩ := Stage.settle (rs := [(j.pl.vm + 424#64, 8)]) ⟨M.kept, .refl⟩ at1
    (by omega) effect (fun q mem => ⟨q, mem, .refl q⟩) (fun q mem => by
      obtain rfl := List.mem_singleton.mp mem
      exact tap0) (held.away (by decide)) (held.under (by decide))
  have T := Tapped.after M b
  rw [Nat.zero_add] at T
  have at_ := at1.back back
  by_cases nil : y.regs 0 = 0
  swap
  · exact (T.breaks N.toTurnCode top canonical hold start at_ nil).mono
      fun t broke => .inl ⟨fun ok => nil (verdict.mpr ok), broke⟩
  obtain ⟨obj, P⟩ := passed nil
  have object : GoOwned j.p j.H w.a w.I obj 72 y.mem :=
    .fresh frame0 P.object.1 P.new.1 (fun i lt was => P.new.2.1 i lt (hidden.grown.live _ was))
      P.new.2.2
  have E2 := (E.forget (F := [(152, 8, word 2), (160, 8, 0), (376, 8, 0), (136, 8, word 2),
      (128, 8, j.pl.table), (80, 2, 0), (328, 8, 0)]) fun q mem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [View.fields, listed, count, index, ordinal, counted, two]).after b.effect
      fun q mem r one => by
    rcases List.mem_append.mp one with one | one
    · obtain rfl := List.mem_singleton.mp one
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact PayToHash.fields_apart (a := j.pl.vm) (i := 424) (k := 8) (by dsimp only; decide)
          (by decide) (by dsimp only; decide)
    · refine M.kept.clear (E.source q.1 q.2.1 ?_) r one
      revert q
      simp
  refine .block (passes held T.kept step.step user at_ nil) fun z ⟨run, self, mem⟩ =>
    .done (.inr ⟨P.verdict.mp nil, obj, run, self, ?_, ?_, ?_, ?_, ?_⟩)
  · rw [mem]
    exact T
  · rw [mem]
    exact board E2 e0.write fun q mem => mem
  · rw [mem]
    exact ⟨object, P.object.2.2.1, P.object.2.2.2.1⟩
  · rw [mem]
    exact P.held
  · rw [mem]
    exact P.marked nil

end BtcLean.Impl.ISA.X86.WitnessTap
