import BtcLean.Impl.ISA.LoopEngineArea
import BtcLean.Impl.ISA.RV64.LoopPassTapped
import BtcLean.Impl.ISA.RV64.LoopVerifies
import BtcLean.Impl.ISA.RV64.TreePathAdded
import BtcLean.Impl.ISA.RV64.TreePathChosen

/-!
  # Step calls verifyWitnessProgram for a Taproot script path on RV64

  Checked claims:
  * `Passing.leafs`: every run of the call reaches the stored leaf hash, and Step then
    has the pointer to the new Taproot data.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Handler (ground home)
open BtcLean.Impl.ISA.Multisig (Seen)
open BtcLean.Impl.ISA.RV64.WitnessTree (TreeAdded TreeAsked dataField tapFrame treeAdded treeCost)
open BtcLean.Impl.ISA.Spend (earlyVerdict)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Taproot (leafCost)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.Taproot (stripAnnex)

variable {j : Job} {lib : Library} {w : Turn} {m heap : Memory} {link back wit : Word}
  {I : Word → Prop} {r : Nat → Word} {post : State → Prop} {witness inputs : List (List UInt8)}
  {key control script : List UInt8} {n room cost below e fee most more : Nat}

/-- The ground of a call from Step. -/
abbrev callGround (j : Job) (w : Turn) (heap : Memory) : Handler.Ground :=
  ground j ⟨0, ⟨0, 0, []⟩, 0, w.st, w.a, w.g, w.I, w.conds, w.room⟩ heap

/-- What the call takes from the heap before it changes the stacks. -/
abbrev leafPrice (H : GoHeap) (fee more : Nat) (control : List UInt8) : Nat :=
  treeCost H fee more control + leafCost H fee

/-- The function stores the leaf hash. -/
theorem Passing.leafs (h : Passing j w back link n (turnWords j.pl) cost m heap)
    (old : j.ctx.sigVersion ≠ .tapscript) (table : j.pl.table.toNat % 8 = 0)
    (done : w.pos = j.ctx.script.length) (deep : 640 ≤ w.a.depth) (top : 48 ≤ w.a.top)
    (T : TreeAsked j.p lib j.H I heap w.g j.pl.vm wit (384 + (w.a.depth - 640)) below e fee most
      more witness inputs key control script)
    (sub : ∀ x, I x → w.I x ∧ ¬Hits (j.pl.vm + 432, 8) x)
    (guard : ∀ x, Hits (w.g + 16, 8) x → 440 ≤ (x - j.pl.vm).toNat)
    (cached : writerAssert.Cached j.p j.H heap)
    (early : earlyVerdict key control script = none)
    (rich : leafPrice j.H fee more control ≤ j.H.room heap)
    (ret : r 1 = btcdRV64EngineStepBase + word 768) (stack : r 2 = w.a.sp - word 256)
    (thread : r 27 = w.g) (args : r 10 = j.pl.vm ∧ r 11 = wit ∧ r 12 = word witness.length ∧
      r 13 = word room)
    (next : ∀ t o text total size, script.length ≤ size → size < 2 ^ 63 →
      (Span (Seen j.p I) text script.length ∧
        ∀ i (h : i < script.length), heap (text + word i) = script[i].toBitVec) →
      TreeAdded (callGround j w heap) (w.a.sp - word 640) (w.a.depth - 640)
        (leafPrice j.H fee more control)
        (tapFrame (btcdRV64EngineStepBase + word 768) j.pl.vm wit total room text script.length
          size ((stripAnnex witness).length - 2)) wit witness.length (stripAnnex witness).length
        script o t →
      Passing (j.tapped o) w back link n (turnWords j.pl) (cost + leafPrice j.H fee more control)
        (Loop.tapped j.pl.vm o m) t.mem → Served j.p lib post t) :
    Served j.p lib post ⟨btcdRV64VerifyWitnessProgramBase, r, heap⟩ := by
  have E : Engine j.p w.I j.ctx j.pl m := h.ready.holds.engine
  have area := verify_area (w := w) deep
  have up : w.a.sp - word 640 + word 384 = w.a.sp - word 256 := congrArg StackArea.sp area
  have down {J : Word → Prop} {o : Word} {l : Nat} (own : GoOwned j.p j.H w.a J o l m) :
      GoOwned j.p j.H ⟨w.a.sp - word 640 + word 384, 384 + (w.a.depth - 640), 48⟩ J o l heap := by
    rw [area]
    exact (own.after h.spent.grown).callee h.frames.frame (by omega) (by omega)
  have still := h.ready.holds.still
  have last : (j.pl.vm + 424, 8) ∈ stillWords j.pl.vm := by simp [stillWords]
  have all : Span (fun x => j.H.Safe w.a.sp m x ∧ w.a.Off x) j.pl.vm 440 :=
    h.ready.holds.whole (fun x mem => ⟨h.ready.frame.safe x mem, h.ready.frame.off x mem⟩)
      (fun r mem => by
        have own := h.ready.holds.owned r (List.mem_append_left _ (List.mem_append_left _ mem))
        exact ⟨own.read.1, fun i lt => ⟨own.safe.2 i lt, own.off.2 i lt⟩⟩)
      fun r mem => ⟨(still r mem).read.1, fun i lt =>
        ⟨(still r mem).safe.2 i lt, (still r mem).off.2 i lt⟩⟩
  have whole : GoOwned j.p j.H w.a (fun _ => False) j.pl.vm 440 m :=
    ⟨E.read, E.write, all.mono fun _ h => h.1, all.mono fun _ h => h.2, nofun⟩
  refine treeAdded (G := callGround j w heap) (f := w.a.sp - word 640) (d := w.a.depth - 640)
    (s := ⟨btcdRV64VerifyWitnessProgramBase, r, heap⟩) T sub (by
      rw [area]
      exact h.stage.callee (by omega) (by omega) rfl) (down whole) (down (still _ last)) guard
    (fun x hit q one => Nat.le_of_not_lt fun other => ?_) cached early rich rfl rfl
    (stack.trans up.symm) thread ret (by decide) args
    fun t o text total size fits limit bytes A => next t o text total size fits limit bytes A ?_
  · have there : q ∈ cells j.pl w.conds w.room j.ctx.sigVersion := by
      have : q = (j.pl.vm + 296, 8) ∨ q = (j.pl.main, 24 * j.pl.rows) := by
        simpa [home, ground] using one
      rcases this with rfl | rfl
      · exact List.mem_of_getElem? (i := 1) rfl
      · exact List.mem_of_getElem? (i := 5) rfl
    exact h.ready.holds.clear _ last q there x hit other
  have own := (still _ last).after h.spent.grown
  have spent := A.spent
  rw [up] at spent
  have T1 := h.tapped (o := o) old table done
  have s1 : GoSpent j.H (w.a.sp - word 256) [(w.a.sp - word 256 + word 8, 32)]
      (leafPrice j.H fee more control) (Loop.tapped j.pl.vm o heap) t.mem :=
    GoSpent.tapped (rs := [(w.a.sp - word 256 + word 8, 32)]) spent (tapped_back own heap) A.held
  have s2 : GoSpent j.H (w.a.sp - word 256) (slots (w.a.sp - word 256) :: [])
      (leafPrice j.H fee more control) (Loop.tapped j.pl.vm o heap) t.mem := s1.mono fun q mem => by
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨_, .head _, 0, (BitVec.add_zero _).symm, show 0 + 32 ≤ 40 by decide⟩
  have T2 := T1.called .none s2 nofun
  exact { T2 with spent := late_spread (ex := []) T2.spent }

end BtcLean.Impl.ISA.RV64.Loop
