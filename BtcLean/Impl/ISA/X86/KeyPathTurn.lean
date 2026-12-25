import BtcLean.Impl.ISA.X86.KeyPathGiven
import BtcLean.Impl.ISA.X86.KeyPathMarked
import BtcLean.Impl.ISA.X86.KeyPathNeeds
import BtcLean.Impl.ISA.X86.KeyPathRun
import BtcLean.Impl.ISA.X86.WitnessTurnAsked

/-!
  # Step spends an output by the key path of Taproot on x86-64

  At the end of an output script with a version-one program Step calls
  verifyWitnessProgram. For a program of 32 bytes and a witness without a
  script this call checks one signature.

  Checked claims:
  * If Script rejects the signature, the loop returns an error.
  * If Script accepts it, Step goes on as after every script. The engine then
    holds the Taproot data with the mark that the spend succeeds.
-/

namespace BtcLean.Impl.ISA.X86.WitnessKeyPath

open BtcLean.Impl.Btcd.RiscV (DisjointRead Memory Word readLE)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.Spend (TxRead.entry)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Loop
open BtcLean.Impl.ISA.X86.WitnessTurn (Asked View board passes)
open BtcLean.Script (SpendContext)
open BtcLean.Script.Taproot (annex?)

set_option maxRecDepth 65536

variable {j : Job} {lib : Library} {w : Turn} {m m0 : Memory} {link wit prog : Word}
  {cost d d' e fee most low room keyRoom : Nat} {S : Scripts} {s u : State} {v : View}
  {items : List Item} {ctx : SpendContext} {key sig : List UInt8}

/-- The bit of the Taproot rule in the flags of btcd. -/
theorem taproot_flag {flags : Script.Flags} (on : flags.taproot = true) :
    Spend.flagWord flags &&& 65536 ≠ 0 := by
  cases flags
  revert on
  decide +revert +kernel

/-- From the entry of verifyWitnessProgram to the verdict of the signature. -/
theorem _root_.BtcLean.Impl.ISA.X86.WitnessTurn.Asked.taps
    (Y : Asked j w v wit items.length room (outer m (w.a.sp - word 248)) cost m m0 u)
    (N : TurnNeeds j lib d S) (K : KeyNeeds j lib d' e fee most low)
    (G : KeyGiven j.p j.pl.vm ctx prog wit key sig items keyRoom most w.I m) (start : s.mem = m)
    (marked : readLE m (j.pl.vm + 82) 1 = 0)
    (active : j.ctx.flags.taproot = true)
    (rich : low ≤ j.H.room m0 ∧
      keyCost j.H fee (annex? (items.map Item.bytes).reverse) ≤ j.H.room m0)
    (top : 64 ≤ w.a.top) (canonical : link.toNat < 2 ^ 47)
    (hold : Holding link j.pl.vm w.a.sp m) :
    Served j.p lib (fun t =>
      (ctx.checkSchnorrSignature (annex? (items.map Item.bytes).reverse) none sig key ≠ .ok () ∧
        Broke j w link s t) ∨
      (ctx.checkSchnorrSignature (annex? (items.map Item.bytes).reverse) none sig key = .ok () ∧
        ∃ obj, Marked j w obj
          (cost + keyCost j.H fee (annex? (items.map Item.bytes).reverse)) m t)) u := by
  obtain ⟨at1, ⟨t0, t3, t1, t7⟩, M, E, listed, count, index, ordinal, counted, small⟩ := Y
  have h := M.ready
  have big : j.need + 256 ≤ w.a.depth := h.area.1
  have deep := K.deep
  have e0 : Engine j.p w.I j.ctx j.pl m := h.holds.engine
  have held : PayToHash.Tail.Held turnLayout j.pl.vm (stepSaved j.pl.vm
      (btcdAMD64ExecuteLoopBase + word 31) (outer m (w.a.sp - word 248))) := held_turn
  have code := N.code _ _ h.extra
  have user := (N.clear _ _ h.extra).needs.slices.user
  obtain ⟨same0, frame0⟩ := M.steady
  have hidden := at1.hidden M.kept.frame (by omega)
  have inside := M.kept.entered at1 (by omega)
  have same : ∀ x, w.I x → u.mem x = m x := inside.frame.same
  have extra := j.steady _ _ _ u.mem h.extra fun x mem => ⟨mem, same x mem⟩
  have fixed : Span w.I j.pl.vm 128 := e0.fixed (j.pl.vm, 128) (.head _)
  -- The engine at the entry of the call.
  have E1 := E.kept (M.kept.rebase.entered at1 (by omega))
  have words (off : Nat) (inner : 384 ≤ off ∧ off + 8 ≤ 416) :
      readLE u.mem (j.pl.vm + word off) 8 = readLE m (j.pl.vm + word off) 8 := by
    refine Eq.trans ?_ (turn_read h M.spent off inner)
    have part := (E.source off 8 (by omega)).2.1
    exact hidden.read part nofun
  have low1 (off n : Nat) (fits : off + n ≤ 128) :
      readLE u.mem (j.pl.vm + word off) n = readLE m (j.pl.vm + word off) n :=
    Taproot.read_kept same (fixed.field off n fits)
  have seat0 : Seat j.p j.H ⟨w.a.sp - word 248, w.a.depth - 248, turnLayout.top⟩ w.I j.pl.vm m0 :=
    ⟨E.whole.1, e0.write, E.whole.2.1, E.whole.2.2, (tap_own h).apart⟩
  have tap0 := seat0.slot
  have sp : u.regs 4 = w.a.sp - word 248 - word 8 := at1.1.stack
  have seat : Seat j.p j.H ⟨u.regs 4, w.a.depth - 256, 40⟩ w.I j.pl.vm u.mem := by
    rw [sp]
    exact (seat0.callee M.kept.frame (k := 8) (d := w.a.depth - 256) (top := 40)
      (by dsimp only; omega) (show 40 ≤ 8 + turnLayout.top by decide)).after hidden.grown
  have input := G.input.steady fun x mem => ⟨mem, same x mem⟩
  have some' : (items.map Item.bytes).reverse.length = items.length := by simp
  have args := G.moved fixed same (fun x mem => .inl mem) (J := RV64.WitnessKeyPath.Wide w.I
    j.pl.vm) fun off one => words off (by omega)
  have room1 := hidden.grown.room
  have at0 : j.pl.vm + word 0 = j.pl.vm := BitVec.add_zero _
  have flags := low1 0 4 (by decide)
  rw [at0] at flags
  refine (keyRun (prog := prog) (cap := word room)
    (at1.enter M.kept.frame (K.code _ _ h.extra) (d := w.a.depth - 256) (by omega) (by decide)
      (by decide)) (K.code _ _ extra) (K.spend _ _ extra)
    (K.tools _ _ extra) (K.cached _ (by omega)) seat ⟨deep.1, by omega⟩
    ⟨t0, t3, by rw [t1, some'], t7⟩
    ⟨(words 392 (by decide)).trans G.names.1, (words 400 (by decide)).trans
      (G.names.2.1.trans (by rw [G.size]; rfl))⟩ input.some.1
    ((words 384 (by decide)).trans G.names.2.2) ((low1 82 1 (by decide)).trans marked)
    (by rw [flags, e0.flags]; exact taproot_flag active)
    (by rw [some']; exact input.witness.table)
    (by rw [some']; exact G.sizes) args rfl
    (by
      rw [show j.pl.vm + 8 + 8 = j.pl.vm + 16 by rw [BitVec.add_assoc]; rfl]
      have slice := input.slice.1
      rwa [show ∀ x : Word, x + 0 = x from BitVec.add_zero] at slice) (by omega)).bind
    fun y ⟨back, effect, obj, P⟩ => ?_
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
      fun t broke => .inl ⟨fun ok => nil (P.verdict.mpr ok), broke⟩
  have object : GoOwned j.p j.H w.a w.I obj 72 y.mem :=
    .fresh frame0 P.object.1 P.new.1 (fun i lt was => P.new.2.1 i lt (hidden.grown.live _ was))
      P.new.2.2
  have E2 := (E.forget (F := [(152, 8, word 2), (160, 8, 0), (376, 8, 0), (136, 8, word 2),
      (128, 8, j.pl.table), (80, 2, 0), (328, 8, 0)]) fun q mem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [View.fields, listed, count, index, ordinal, counted]).after b.effect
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
  refine .block (passes held T.kept code.step user at_ nil) fun z ⟨run, self, mem⟩ =>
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

end BtcLean.Impl.ISA.X86.WitnessKeyPath
