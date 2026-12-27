import BtcLean.Impl.ISA.RV64.KeyPathAsked
import BtcLean.Impl.ISA.RV64.LoopTapDecided
import BtcLean.Impl.ISA.RV64.WitnessVacant

/-!
  # The answers of verifyWitnessProgram for Taproot spends on RV64

  Checked claims:
  * `Passing.keyed`: for a key path spend the answer is the verdict on the signature.
  * `Passing.early`: the answer for a script path spend that starts no script.
  * `Passing.vacant`: without a witness the answer is an error.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Handler (Stage ground)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.RV64.WitnessKeyPath (KeyAsked Wide keyCost keyRun)
open BtcLean.Impl.ISA.RV64.WitnessStart (Stored VacantAsked)
open BtcLean.Impl.ISA.RV64.WitnessTree (TreeAsked treeRuns treeCost)
open BtcLean.Impl.ISA.Spend (earlyVerdict)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

variable {j : Job} {lib : Library} {w : Turn} {m heap : Memory} {link back prog wit : Word}
  {S : Scripts}
  {I : Word → Prop} {r : Nat → Word} {witness inputs : List (List UInt8)}
  {key control script sig : List UInt8} {spend : Script.SpendContext}
  {n room cost below e fee most more : Nat} {ok : Bool}

/-- All bytes in use beside the engine and the stack can be the inputs of the function. -/
theorem Passing.beside (h : Passing j w back link n (turnWords j.pl) cost m heap)
    (deep : 640 ≤ w.a.depth) (top : 48 ≤ w.a.top)
    (guard : ∀ x, Hits (w.g + 16, 8) x → 440 ≤ (x - j.pl.vm).toNat) :
    GoFrame j.p j.H ⟨w.a.sp - word 256, w.a.depth - 256, 40⟩ w.g (Beside j w heap) heap heap ∧
      GoOwned j.p j.H ⟨w.a.sp - word 256, w.a.depth - 256, 40⟩ (Beside j w heap) j.pl.vm 440 heap ∧
      ∀ x, w.I x ∧ ¬Hits (j.pl.vm + 432, 8) x → Wide (Beside j w heap) j.pl.vm x := by
  have E : Engine j.p w.I j.ctx j.pl m := h.ready.holds.engine
  have still := h.ready.holds.still
  have last : (j.pl.vm + 424, 8) ∈ stillWords j.pl.vm := by simp [stillWords]
  have st : Stage (ground j ⟨0, ⟨0, 0, []⟩, 0, w.st, w.a, w.g, w.I, w.conds, w.room⟩ heap)
      ⟨w.a.sp - word 256, w.a.depth - 256, 48⟩ heap :=
    h.stage.callee (k := 256) (d := w.a.depth - 256) (top := 48) (by omega) (by omega) rfl
  have fr : GoFrame j.p j.H ⟨w.a.sp - word 256, w.a.depth - 256, 40⟩ w.g w.I heap heap :=
    st.frame.enter le_rfl (show 40 ≤ 48 by decide)
  have down {J : Word → Prop} {o : Word} {l : Nat} (own : GoOwned j.p j.H w.a J o l m) :
      GoOwned j.p j.H ⟨w.a.sp - word 256, w.a.depth - 256, 40⟩ J o l heap :=
    (own.after h.spent.grown).callee h.frames.frame (k := 256) (by omega) (by omega)
  have all : Span (fun x => j.H.Safe w.a.sp m x ∧ w.a.Off x) j.pl.vm 440 :=
    h.ready.holds.whole (fun x mem => ⟨h.ready.frame.safe x mem, h.ready.frame.off x mem⟩)
      (fun r mem => by
        have own := h.ready.holds.owned r (List.mem_append_left _ (List.mem_append_left _ mem))
        exact ⟨own.read.1, fun i lt => ⟨own.safe.2 i lt, own.off.2 i lt⟩⟩)
      fun r mem => ⟨(still r mem).read.1, fun i lt =>
        ⟨(still r mem).safe.2 i lt, (still r mem).off.2 i lt⟩⟩
  have whole : GoOwned j.p j.H ⟨w.a.sp - word 256, w.a.depth - 256, 40⟩ (fun _ => False) j.pl.vm 440
      heap := down ⟨E.read, E.write, all.mono fun _ h => h.1, all.mono fun _ h => h.2, nofun⟩
  have field := down (still _ last)
  refine ⟨{ fr with
    guard := ⟨fr.guard.1, fr.guard.2.1, fr.guard.2.2.1, fun i lt =>
      ⟨fr.safe _ (fr.guard.2.2.2 i lt), fr.off _ (fr.guard.2.2.2 i lt),
        guard _ (hits_offset lt)⟩⟩
    off := fun _ mem => mem.off
    same := fun _ _ => rfl
    safe := fun _ mem => mem.safe }, { whole with apart := fun _ mem => mem.apart }, ?_⟩
  intro x ⟨one, away⟩
  have small := E.read.1
  by_cases low : (x - j.pl.vm).toNat < 424
  · exact .inr low
  refine .inl ⟨fr.safe x one, fr.off x one, Nat.le_of_not_lt fun high => ?_⟩
  have tap := field.apart x one
  dsimp only [Hits, word] at tap away
  bv_omega

/-- The function checks the signature of a key path spend. -/
theorem Passing.keyed (h : Passing j w back link n (turnWords j.pl) cost m heap)
    (deep : 640 ≤ w.a.depth) (top : 48 ≤ w.a.top)
    (K : KeyAsked j.p lib j.H I heap j.pl.vm wit (w.a.depth - 256) below e fee most spend witness
      key sig)
    (sub : ∀ x, I x → w.I x ∧ ¬Hits (j.pl.vm + 432, 8) x)
    (guard : ∀ x, Hits (w.g + 16, 8) x → 440 ≤ (x - j.pl.vm).toNat)
    (cached : writerAssert.Cached j.p j.H heap)
    (rich : keyCost j.H fee (Script.Taproot.annex? witness) ≤ j.H.room heap)
    (ret : r 1 = btcdRV64EngineStepBase + word 768) (stack : r 2 = w.a.sp - word 256)
    (thread : r 27 = w.g) (args : r 10 = j.pl.vm ∧ r 11 = wit ∧ r 12 = word witness.length) :
    Served j.p lib (Answer j w (keyCost j.H fee (Script.Taproot.annex? witness))
      (spend.checkSchnorrSignature (Script.Taproot.annex? witness) none sig key = .ok ()) heap)
      ⟨btcdRV64VerifyWitnessProgramBase, r, heap⟩ := by
  obtain ⟨frame, own, wide⟩ := h.beside deep top guard
  have more : ∀ x, I x → Wide (Beside j w heap) j.pl.vm x := fun x mem => wide x (sub x mem)
  have same : ∀ x, I x → heap x = heap x := fun _ _ => rfl
  exact (keyRun (s := ⟨_, r, heap⟩) (K.program.move more same) (K.spends.move more same)
    (K.build.carry more same le_rfl) rfl frame cached own K.aligned K.deep stack thread ret
    (by decide) ⟨args.1, args.2.1, args.2.2, rfl⟩ ⟨rfl, K.found.2⟩ K.found.1 K.version K.unmarked
    K.active (K.rows.mono fun x h => ⟨h.1, more x h.2⟩) K.rowsAligned K.shape
    (K.args.kept same more fun _ _ => rfl) rfl K.table rich).mono fun t K => .inl K

/-- The rule of Script decides a script path spend before it runs the script. -/
theorem Passing.early (h : Passing j w back link n (turnWords j.pl) cost m heap)
    (deep : 640 ≤ w.a.depth) (top : 48 ≤ w.a.top)
    (T : TreeAsked j.p lib j.H I heap w.g j.pl.vm wit (w.a.depth - 256) below e fee most
      more witness inputs key control script)
    (sub : ∀ x, I x → w.I x ∧ ¬Hits (j.pl.vm + 432, 8) x)
    (guard : ∀ x, Hits (w.g + 16, 8) x → 440 ≤ (x - j.pl.vm).toNat)
    (cached : writerAssert.Cached j.p j.H heap)
    (early : earlyVerdict key control script = some ok)
    (rich : treeCost j.H fee more control ≤ j.H.room heap)
    (ret : r 1 = btcdRV64EngineStepBase + word 768) (stack : r 2 = w.a.sp - word 256)
    (thread : r 27 = w.g) (args : r 10 = j.pl.vm ∧ r 11 = wit ∧ r 12 = word witness.length) :
    Served j.p lib (Answer j w (treeCost j.H fee more control) (ok = true) heap)
      ⟨btcdRV64VerifyWitnessProgramBase, r, heap⟩ := by
  obtain ⟨frame, own, wide⟩ := h.beside deep top guard
  refine treeRuns (Q := Beside j w heap) T (fun x mem => wide x (sub x mem)) (fun _ _ => rfl)
    (fun _ _ _ => rfl) rfl stack thread ret (by decide) args frame cached own rich
    (fun t o _ u ok' some_ K => ?_) fun t o _ u none_ => absurd (none_.symm.trans early) nofun
  obtain rfl : ok' = ok := Option.some.inj (some_.symm.trans early)
  exact .done (.inl ⟨o, K⟩)

/-- Without a witness the function returns an error. -/
theorem Passing.vacant (h : Passing j w back link n (turnWords j.pl) cost m heap)
    (N : EndNeeds j lib S) (deep : 680 ≤ w.a.depth) (top : 48 ≤ w.a.top)
    (code : ∀ I m, j.extra I m → Linked j.p I m (btcdRV64VerifyWitnessProgramBase,
      btcdRV64VerifyWitnessProgram))
    (stored : Stored j.p heap j.pl.vm prog 32 1)
    (active : readLE heap j.pl.vm 4 &&& 65536 ≠ 0 ∧ readLE heap (j.pl.vm + 82) 1 = 0)
    (rich : j.H.charge 24 ≤ j.H.room heap)
    (ret : r 1 = btcdRV64EngineStepBase + word 768) (stack : r 2 = w.a.sp - word 256)
    (thread : r 27 = w.g) (args : r 10 = j.pl.vm ∧ r 11 = wit ∧ r 12 = word 0 ∧ r 13 = word room) :
    Served j.p lib (Answer j w (j.H.charge 24) False heap)
      ⟨btcdRV64VerifyWitnessProgramBase, r, heap⟩ := by
  have E : Engine j.p w.I j.ctx j.pl m := h.ready.holds.engine
  have area : (⟨w.a.sp - word 640 + word 384, 384 + (w.a.depth - 640), 48⟩ : StackArea) =
      w.a.callee 256 (w.a.depth - 256) 48 := verify_area (w := w) (by omega)
  have at_ : w.a.sp - word 640 + word 384 = w.a.sp - word 256 := congrArg StackArea.sp area
  have own := h.ready.holds.still (j.pl.vm + 384, 32) (.tail _ (.tail _ (.head _)))
  have H : VacantAsked (callGround j w heap) lib (w.a.sp - word 640) (w.a.depth - 640)
      (btcdRV64EngineStepBase + word 768) prog := {
    code := fun m' same => code _ _ (j.steady _ _ _ _ h.extra fun y mem => ⟨.inl mem, same y mem⟩)
    box := fun m' same => N.box ⟨0, ⟨0, 0, []⟩, 0, w.st, w.a, w.g, fun y => w.I y ∨ False, w.conds,
      w.room⟩ m' (j.steady _ _ _ _ h.extra fun y mem => ⟨.inl mem, same y mem⟩)
    stage := by
      rw [area]
      exact h.stage.callee (by omega) (by omega) rfl
    deep := by omega
    even := by decide
    stored := stored
    fields := by
      rw [area]
      exact (own.after h.spent.grown).callee h.frames.frame (by omega) (by omega)
    flags := E.fixed (j.pl.vm, 128) (.head _)
    active := active
    rich := rich }
  refine (H.runs ret (stack.trans at_.symm) thread args).mono fun t ⟨⟨pc, sp, g, spent⟩, bad⟩ =>
    .inr ⟨id, pc, sp.trans at_, g, bad, ?_⟩
  rw [show w.a.sp - word 640 + word 392 = w.a.sp - word 640 + word 384 + word 8 by
    rw [BitVec.add_assoc]; rfl, at_] at spent
  refine spent.mono fun q mem => ?_
  obtain rfl := List.mem_singleton.mp mem
  exact ⟨_, .head _, 0, (BitVec.add_zero _).symm, show 0 + 32 ≤ 40 by decide⟩

end BtcLean.Impl.ISA.RV64.Loop
