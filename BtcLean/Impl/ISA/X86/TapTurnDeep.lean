import BtcLean.Impl.ISA.X86.LeafNeeds
import BtcLean.Impl.ISA.X86.LoopHeadless
import BtcLean.Impl.ISA.X86.TapStartDeepRun
import BtcLean.Impl.ISA.X86.TapTurn

/-!
  # Step refuses a tapscript with more than 1,000 inputs on x86-64

  If the inputs do not fit in the table of the main stack, then verifyWitnessProgram writes the
  header of this stack, which is an input for all other steps of the loop. The function returns
  an error in this case, so no other step needs this header.

  Checked claim: `Asked.overflows`: for a tapscript that starts with more than 1,000 items, the
  loop returns an error.
-/

namespace BtcLean.Impl.ISA.X86.WitnessTurn

open BtcLean.Impl.Btcd.RiscV (Memory Word readLE)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item Seen)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.Spend (earlyVerdict)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Loop
open BtcLean.Impl.ISA.X86.PayToHash (RowPrice)
open BtcLean.Impl.ISA.X86.WitnessKeyPath (Seat)
open BtcLean.Impl.ISA.X86.WitnessTree (TreeGiven crowdedCost crowdedWrites tapCost)

set_option maxRecDepth 65536

variable {j : Job} {lib : Library} {w w' : Turn} {m m0 heap : Memory} {link wit prog : Word}
  {cost d f less low e fee pay most more i room need : Nat} {u : State} {v : View}
  {o : Nat → Word} {items : List Item} {key control script : List UInt8}
  {inputs : List (List UInt8)}

/-- What the loop needs for a tapscript with too many inputs. The inputs of verifyWitnessProgram
lie outside the header of the main stack. The runtime calls get `f` bytes of the stack, and a
call of the library takes `fee` bytes of the heap. -/
structure Crowded (j : Job) (lib : Library) (w : Turn) (i : Nat) (prog wit : Word)
    (key control script : List UInt8) (inputs : List (List UInt8)) (items : List Item)
    (room most f fee more : Nat) (m : Memory) : Prop where
  /-- The premises of the proofs do not need the header. -/
  extra : ∀ I m, j.extra I m → j.extra (headless j.pl.vm I) m
  /-- The bound of the stack in the goroutine is no part of it. -/
  guard : Span (headless j.pl.vm w.I) (w.g + 16) 8
  /-- Neither is the list of scripts. -/
  records : Span (Seen j.p (headless j.pl.vm w.I)) j.pl.table 48
  /-- Neither are the output key, the transaction and the witness. -/
  tree : TreeGiven j.p j.pl.vm i prog wit key control script inputs items room most
    (headless j.pl.vm w.I) m
  /-- The runtime can move the table of the stack. -/
  grows : GrowsRows j.p lib j.H f
  /-- The heap for the longer table. -/
  price : ∃ rate, RowPrice j.H rate ∧
    j.fee + 4 * j.H.charge 24 + tapCost j.H fee more control inputs.length +
      3 * inputs.length * rate ≤ w.spare

/-- These facts survive the run of a script. -/
theorem Crowded.went
    (C : Crowded j lib w i prog wit key control script inputs items room most f fee more m)
    (h : Ready (j.under need) w m) (went : Went (j.under need) w w' cost m heap) :
    Crowded j lib w' i prog wit key control script inputs items room most f fee more heap := by
  have wide : ∀ x, headless j.pl.vm w.I x → headless j.pl.vm w'.I x := fun x mem =>
    ⟨(went.inputs x).mpr (.inl mem.1), mem.2⟩
  exact { C with
    guard := by
      rw [went.same.2.1]
      exact C.guard.mono wide
    records := C.records.mono fun x s => ⟨s.1, wide x s.2⟩
    tree := C.tree.kept (fun x mem =>
        ⟨wide x mem, (h.stretch (loop_stretch went.spent)).1 x mem.1⟩)
      fun off one => went.rest_read h.toPrimed (o := 384) (k := 48) off 8 (by simp [restWords,
        word]) (by omega)
    price := by rw [went.same.2.2]; exact C.price }

/-- They survive stores to the stack area. -/
theorem Crowded.off
    (C : Crowded j lib w i prog wit key control script inputs items room most f fee more m)
    (h : Ready (j.under need) w m) (away : ∀ x, w.a.Off x → heap x = m x) :
    Crowded j lib w i prog wit key control script inputs items room most f fee more heap := by
  refine { C with
    tree := C.tree.kept (fun x mem => ⟨mem, away x (h.frame.off x mem.1)⟩) fun off one => ?_ }
  have span : Span w.a.Off (j.pl.vm + word off) 8 :=
    (h.holds.engine_off h.frame).field off 8 (by omega)
  exact Taproot.read_kept away span

/-- From the entry of verifyWitnessProgram to the error of the loop. -/
theorem Asked.overflows (Y : Asked j w v [] wit items.length room o cost m m0 u)
    (N : TurnCode j lib d) (L : LeafNeeds j lib f less low e fee pay most more)
    (C : Crowded j lib w i prog wit key control script inputs items room most f fee more m)
    (early : earlyVerdict key control script = none) (many : 1000 < inputs.length)
    (two : j.pl.count = 2 ∧ v.limit = 2) (number : v.number = 1) (top : 64 ≤ w.a.top)
    (canonical : link.toNat < 2 ^ 47) (hold : Holding link j.pl.vm w.a.sp m)
    (rich : w.spare ≤ j.H.room m0 + 2 * j.H.charge 24) :
    Served j.p lib (Over j w link [(j.pl.vm + 288, 24)] False m) u := by
  obtain ⟨at1, args, M, E, ⟨listed, count, index, ordinal, counted, small⟩, -⟩ := Y
  obtain ⟨rate, price, copies⟩ := C.price
  have h := M.ready
  have big : j.need + 256 ≤ w.a.depth := h.area.1
  have deep := L.deep
  have sub : ∀ x, headless j.pl.vm w.I x → w.I x := fun _ => And.left
  have e0 : Engine j.p w.I j.ctx j.pl m := h.holds.engine
  have held : PayToHash.Tail.Held turnLayout j.pl.vm (stepSaved j.pl.vm
      (btcdAMD64ExecuteLoopBase + word 31) o) := held_turn
  have extra := C.extra _ _ h.extra
  obtain ⟨same, frame⟩ := M.steady
  have K := kept_fewer M.kept sub C.guard
  have inner : 8 + (w.a.depth - 256) ≤ w.a.depth - 248 := by omega
  have tall : 40 ≤ 8 + turnLayout.top := by decide
  have hidden := at1.hidden K.frame (by omega)
  have inside := K.entered at1 (by omega)
  have E0 := engine_fewer E sub
  have E1 := (E0.forget (View.tap_sets ⟨ordinal, counted, number⟩ j.pl.main)).enter K at1 inner
    tall
  have own := header_owned E e0.write
  have own1 : GoOwned j.p j.H ⟨u.regs 4, w.a.depth - 256, 40⟩ (headless j.pl.vm w.I)
      (j.pl.vm + 288) 24 u.mem := by
    rw [← PayToHash.area_enter (depth := w.a.depth - 248) (slots := turnLayout.top) at1]
    exact (own.after inside.effect.grown).callee inside.frame inner tall
  have words (off : Nat) (one : off = 384 ∨ off = 392 ∨ off = 400 ∨ off = 408) :
      readLE u.mem (j.pl.vm + word off) 8 = readLE m (j.pl.vm + word off) 8 := by
    refine (hidden.read (E.source off 8 (by omega)).2.1 nofun).trans ?_
    have := read_part (h.spread M.free M.spent).2.2.2 (e0.read.field 384 48 (by decide)).1
      (off := off - 384) (k := 8) (by omega)
    rwa [BitVec.add_assoc, show (384 : Word) + word (off - 384) = word off by
      simp only [word]
      bv_omega] at this
  have seat0 : Seat j.p j.H ⟨w.a.sp - word 248, w.a.depth - 248, turnLayout.top⟩
      (headless j.pl.vm w.I) j.pl.vm m0 := ⟨E.whole.1, e0.write, E.whole.2.1, E.whole.2.2,
    fun x mem => (h.tap_own (j := j.under 256)).apart x mem.1⟩
  have sp : u.regs 4 = w.a.sp - word 248 - word 8 := at1.1.stack
  have seat : Seat j.p j.H ⟨u.regs 4, w.a.depth - 256, 40⟩ (headless j.pl.vm w.I) j.pl.vm
      u.mem := by
    rw [sp]
    exact (seat0.callee K.frame (k := 8) (d := w.a.depth - 256) (top := 40) inner tall).after
      hidden.grown
  have room1 := hidden.grown.room
  have mine : ∀ q ∈ crowdedWrites j.pl.vm j.pl.main, GoOwned j.p j.H
      ⟨w.a.sp - word 248, w.a.depth - 248, turnLayout.top⟩ (headless j.pl.vm w.I) q.1 q.2 m0 := by
    intro q mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact own
    rcases List.mem_cons.mp mem with rfl | mem
    · exact seat0.slot
    rcases List.mem_append.mp mem with mem | mem
    · exact E0.own q mem
    · obtain rfl := List.mem_singleton.mp mem
      exact E0.table
  have less : crowdedCost j.H fee more rate control inputs.length ≤
      tapCost j.H fee more control inputs.length + 3 * inputs.length * rate := by
    unfold crowdedCost tapCost
    dsimp only [WitnessStart.crowdCost, WitnessStart.listCost]
    omega
  refine (C.tree.overflows early (L.code _ _ extra) (L.build _ _ extra) (L.tree _ _ extra)
    (L.leaf _ _ extra) (L.cached _ (by omega)) (L.image _ _ extra) L.calls
    (L.error _ _ extra) (L.stack _ _ extra) C.grows price (need := j.need)
    ⟨deep.1, deep.2.1, deep.2.2.1⟩ deep.2.2.2 (fun x mem => ⟨mem, inside.frame.same x mem⟩) words
    (at1.enter K.frame (L.code _ _ extra) (d := w.a.depth - 256) inner tall (by decide))
    (by omega) seat E1 own1 ⟨two.2, count.trans two.1⟩ (by
      change RV64.Span _ v.list 48
      rw [listed]
      exact C.records) small args many (by omega)).bind fun y ⟨back, effect, bad⟩ => ?_
  change Served j.p lib _ y
  have ⟨_, b⟩ := Stage.settle (rs := crowdedWrites j.pl.vm j.pl.main) ⟨K, .refl⟩ at1
    (by omega) effect (fun q mem => ⟨q, mem, .refl q⟩) mine (held.away (by decide))
    (held.under (by decide))
  have thin : GoFrame j.p j.H w.a w.g (headless j.pl.vm w.I) m0 m0 := frame.fewer sub C.guard
  have second := narrow thin (by omega) b.effect K.holds b.kept.holds
  have away : ∀ x, headless j.pl.vm w.I x → Outside (crowdedWrites j.pl.vm j.pl.main) x :=
    fun x mem r one => (mine r one).apart x mem
  have same2 : ∀ x, headless j.pl.vm w.I x → y.mem x = m x := fun x mem =>
    ((second.frame thin away).same x mem).trans (same x mem.1)
  have slot : readLE y.mem (w.a.sp + word 32) 8 = link := by
    refine Eq.trans ?_ ((M.slot (off := 32) (by decide) (by omega)).trans hold.1)
    rw [show w.a.sp + word 32 = w.a.sp - word 248 + word 280 by simp only [word]; bv_omega]
    exact (b.kept.holds (280, 8, o 2) (by simp)).trans (K.holds (280, 8, o 2) (by simp)).symm
  refine (returns_error (w := w) N extra
    (j.steady _ _ _ _ extra fun x mem => ⟨mem, same2 x mem⟩) b.kept frame.held top canonical
    slot (.inr rfl) (at1.back back) bad).mono fun t ⟨run, r0, mem⟩ =>
      ⟨run, iff_of_false r0 id, ?_⟩
  rw [mem]
  refine ⟨_, (M.wide.wider (fun r mem => ?_) le_rfl).trans
    (second.wider (fun r mem => ?_) le_rfl)⟩
  · rcases List.mem_append.mp mem with mem | mem
    · exact absurd mem List.not_mem_nil
    · exact .tail _ (.tail _ mem)
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | (rfl | rfl | rfl | rfl | rfl) | rfl
  · exact .head _
  · exact .tail _ (.tail _ (show _ ∈ stretchWords j w by simp [stretchWords, stillWords]))
  all_goals exact .tail _ (.tail _ (turn_words (by simp [turnWords, M.rows])))

end BtcLean.Impl.ISA.X86.WitnessTurn
