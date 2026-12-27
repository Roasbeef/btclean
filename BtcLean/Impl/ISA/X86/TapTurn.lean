import BtcLean.Impl.ISA.X86.LeafNeeds
import BtcLean.Impl.ISA.X86.LeafReady
import BtcLean.Impl.ISA.X86.TapTurnBetween
import BtcLean.Impl.ISA.X86.WitnessTurnStart

/-!
  # Step gets the answer of verifyWitnessProgram for a tapscript on x86-64

  Checked claims:
  * The loop returns an error if an item for the tapscript is longer than 520 bytes.
  * Else Step goes on with the tapscript. The engine has the script, its stack, and the
    Taproot data with the BIP341 leaf hash and the BIP342 budget.
-/

namespace BtcLean.Impl.ISA.X86.WitnessTurn

open BtcLean.Impl.Btcd.RiscV (Memory Word readLE)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.Spend (earlyVerdict)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Loop
open BtcLean.Impl.ISA.X86.WitnessKeyPath (Seat)
open BtcLean.Impl.ISA.X86.WitnessStart (tapWrites)
open BtcLean.Impl.ISA.X86.WitnessTree (TreeGiven tapCost)

set_option maxRecDepth 65536

variable {j : Job} {lib : Library} {w : Turn} {m m0 : Memory} {link wit prog : Word}
  {cost d f less low e fee pay most more i room : Nat} {u : State} {v : View} {o : Nat → Word}
  {items : List Item} {key control script : List UInt8} {inputs : List (List UInt8)}

/-- The words that verifyWitnessProgram reads for a Taproot output. -/
theorem View.tap_sets (known : v.ordinal = 0 ∧ v.counted = 0 ∧ v.number = 1) (main : Word) :
    ∀ q ∈ v.setup.tapFields main 0, q ∈ v.fields main := by
  obtain ⟨one, two, three⟩ := known
  unfold View.fields
  rw [one, two, three]
  iterate 16
    refine List.forall_mem_cons.mpr ⟨by simp only [setup, List.mem_cons, true_or, or_true], ?_⟩
  exact fun _ mem => absurd mem List.not_mem_nil

/-- From the entry of verifyWitnessProgram to the tapscript. -/
theorem Asked.tapscript (Y : Asked j w v [] wit items.length room o cost m m0 u)
    (N : TurnCode j lib d) (L : LeafNeeds j lib f less low e fee pay most more)
    (G : TreeGiven j.p j.pl.vm i prog wit key control script inputs items room most w.I m)
    (early : earlyVerdict key control script = none) (few : inputs.length ≤ 1000)
    (old : j.ctx.sigVersion ≠ .tapscript) (done : w.pos = j.ctx.script.length)
    (space : Spare j w 2 m) (two : j.pl.count = 2 ∧ v.limit = 2) (number : v.number = 1)
    (top : 64 ≤ w.a.top) (canonical : link.toNat < 2 ^ 47) (hold : Holding link j.pl.vm w.a.sp m)
    (rich : tapCost j.H fee more control inputs.length ≤ j.H.room m0)
    (keep : j.fee ≤ j.H.room m0) :
    Served j.p lib (fun t =>
      ((∃ x ∈ inputs, 520 < x.length) ∧ Over j w link [] False m t) ∨
      ((∀ x ∈ inputs, x.length ≤ 520) ∧ ∃ new obj text size rest,
        rest.map Item.bytes = inputs ∧ LeafReady j w new obj items script m t.mem ∧
        Begun (j.tapped obj) w v o (leafInputs new obj) new text size script rest
          (cost + tapCost j.H fee more control inputs.length) (Loop.tapped j.pl.vm obj m) t))
      u := by
  obtain ⟨at1, args, M, E, ⟨listed, count, index, ordinal, counted, small⟩, -⟩ := Y
  have h := M.ready
  have big : j.need + 256 ≤ w.a.depth := h.area.1
  have deep := L.deep
  have e0 : Engine j.p w.I j.ctx j.pl m := h.holds.engine
  have held : PayToHash.Tail.Held turnLayout j.pl.vm (stepSaved j.pl.vm
      (btcdAMD64ExecuteLoopBase + word 31) o) := held_turn
  have step := N.code _ _ h.extra
  have user := (N.clear _ _ h.extra).needs.slices.user
  have hidden := at1.hidden M.kept.frame (by omega)
  have inside := M.kept.entered at1 (by omega)
  have inner : 8 + (w.a.depth - 256) ≤ w.a.depth - 248 := by omega
  have tall : 40 ≤ 8 + turnLayout.top := by decide
  have words (off : Nat) (one : off = 384 ∨ off = 392 ∨ off = 400 ∨ off = 408) :
      readLE u.mem (j.pl.vm + word off) 8 = readLE m (j.pl.vm + word off) 8 := by
    refine (hidden.read (E.source off 8 (by omega)).2.1 nofun).trans ?_
    have := read_part (h.spread M.free M.spent).2.2.2 (e0.read.field 384 48 (by decide)).1
      (off := off - 384) (k := 8) (by omega)
    rwa [BitVec.add_assoc, show (384 : Word) + word (off - 384) = word off by
      simp only [word]
      bv_omega] at this
  have seat0 : Seat j.p j.H ⟨w.a.sp - word 248, w.a.depth - 248, turnLayout.top⟩ w.I j.pl.vm m0 :=
    ⟨E.whole.1, e0.write, E.whole.2.1, E.whole.2.2, (h.tap_own (j := j.under 256)).apart⟩
  have sp : u.regs 4 = w.a.sp - word 248 - word 8 := at1.1.stack
  have seat : Seat j.p j.H ⟨u.regs 4, w.a.depth - 256, 40⟩ w.I j.pl.vm u.mem := by
    rw [sp]
    exact (seat0.callee M.kept.frame (k := 8) (d := w.a.depth - 256) (top := 40) inner tall).after
      hidden.grown
  have E1 := (E.forget (View.tap_sets ⟨ordinal, counted, number⟩ j.pl.main)).enter M.kept at1 inner
    tall
  have room1 := hidden.grown.room
  refine (G.starts early (L.code _ _ h.extra) (L.build _ _ h.extra) (L.tree _ _ h.extra)
    (L.leaf _ _ h.extra) (L.cached _ (by omega)) (L.image _ _ h.extra) L.calls
    (L.error _ _ h.extra) (L.stack _ _ h.extra) (need := j.need) ⟨deep.1, deep.2.1, deep.2.2.1⟩
    deep.2.2.2 (fun x mem => ⟨mem, inside.frame.same x mem⟩) words
    (at1.enter M.kept.frame (L.code _ _ h.extra) (d := w.a.depth - 256) inner tall (by decide))
    (by omega) seat E1 ⟨two.2, count.trans two.1⟩ (by
      change RV64.Span _ v.list 48
      rw [listed]
      simpa [two.1] using space.records) small args few L.zero (by omega)).bind
    fun y ⟨back, effect, out⟩ => ?_
  change Served j.p lib _ y
  have ⟨_, b⟩ := Stage.settle (rs := tapWrites j.pl.vm j.pl.main) ⟨M.kept, .refl⟩ at1 (by omega)
    effect (fun q mem => ⟨q, mem, .refl q⟩) (fun q mem => by
      rcases List.mem_cons.mp mem with rfl | mem
      · exact seat0.slot
      rcases List.mem_append.mp mem with mem | mem
      · exact E.own q mem
      · obtain rfl := List.mem_singleton.mp mem
        exact E.table) (held.away (by decide)) (held.under (by decide))
  rw [Nat.zero_add] at b
  have at_ := at1.back back
  have T {obj : Word} := M.tapped (obj := obj) old space.table.1 done b
  rcases out with ⟨bad, long⟩ | ⟨nil, short, new, text, size, rest, obj, bytes, S⟩
  · refine ((T rfl).breaks N.tapped top canonical (hold.tapped h top) (.inr rfl) at_ bad).mono
      fun t broke => .inl ⟨long, Over.untapped (ver := .base)
        (obj := readLE y.mem (j.pl.vm + 424) 8) h old nofun ?_⟩
    rwa [show tapWords _ Script.SigVersion.base = [] from rfl, List.append_nil]
  have none : v.setup.rows = [] := ite_eq_right (by
    change ¬v.count < v.limit
    omega)
  have grown1 : j.H.Grown _ m u.mem := M.spent.grown.trans hidden.grown
  have T := T (S.fields (424, 8, obj) (by simp))
  refine .block (passes held b.kept step.step user at_ nil) fun z ⟨run, self, mem⟩ =>
    .done (.inr ⟨short, new, obj, text, size, rest, bytes, ?_, run, self, ?_, fun x one => ?_, ?_,
      ?_, ?_, ?_⟩)
  · rw [mem]
    exact ⟨⟨S.object.read, S.object.write, fun i lt was => S.object.free i lt
      (grown1.live _ was), S.object.live⟩, ⟨S.place.1, S.place.2.1⟩, S.place.2.2.2, S.ready⟩
  · rw [mem, none]
    exact T
  · rw [mem]
    have used : j.H.live y.mem x ∧ ¬j.H.live u.mem x := by
      rcases leafInputs_part one with one | one <;> obtain ⟨i, lt, rfl⟩ := one.offset
      · exact ⟨S.list.live i lt, S.list.free i lt⟩
      · exact ⟨S.object.live i lt, S.object.free i lt⟩
    exact ⟨used.1, .inl fun was => used.2 (grown1.live _
      ((tapped_back (h.tap_own (j := j.under 256)) m).live _ was))⟩
  · rw [mem]
    refine count.trans two.1 ▸ S.entry.kept fun x one => ⟨one.imp_right .inl, rfl⟩
  · rw [mem]
    exact S.rows
  · rw [mem]
    exact S.items
  · rw [mem]
    refine { (E.forget (F := []) nofun).after b.effect nofun with
      fields := fun q one => S.fields q ?_
      inside := by simp }
    revert q
    rw [View.last, index, count, two.1]
    iterate 8
      refine List.forall_mem_cons.mpr ⟨by simp [View.setup, index, count, two.1], ?_⟩
    exact fun _ mem => absurd mem List.not_mem_nil

end BtcLean.Impl.ISA.X86.WitnessTurn
