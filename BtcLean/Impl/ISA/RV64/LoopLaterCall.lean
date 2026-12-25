import BtcLean.Impl.ISA.LoopLaterInput
import BtcLean.Impl.ISA.LoopLaterRule
import BtcLean.Impl.ISA.RV64.LoopPassed
import BtcLean.Impl.ISA.RV64.WitnessAcceptRuns

/-!
  # Step calls verifyWitnessProgram for a later version on RV64

  Checked claims:
  * The state of Step meets the premises of the call.
  * The function returns nil. The main stack and all words that Step needs later survive.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Handler (ground home)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64.WitnessStart (AcceptCode LaterAsked)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

variable {j : Job} {lib : Library} {w : Turn} {m heap : Memory} {link back prog wit : Word}
  {program : List UInt8} {x : Item} {rs : List (Word × Nat)} {r : Nat → Word}
  {i n k count room cost : Nat} {nested : Bool}

/-- The state of the engine for the call. -/
abbrev calling (j : Job) (w : Turn) (heap : Memory) : Handler.Ground :=
  ground j ⟨0, ⟨0, 0, []⟩, 0, w.st, w.a, w.g, w.I, w.conds, w.room⟩ heap

/-- The flag words of the engine for the checks of a later version. -/
theorem later_flags (flags : Script.Flags) : Spend.flagWord flags &&& 8192 = 0 ∧
    (flags.taproot = false → Spend.flagWord flags &&& 65536 = 0) := by
  cases flags
  decide +revert +kernel

/-- The stack area of the call is below the frame of Step. -/
theorem later_area (deep : 640 ≤ w.a.depth) :
    (⟨w.a.sp - word 640 + word 384, 384 + (w.a.depth - 640), 48⟩ : StackArea) =
      w.a.callee 256 (w.a.depth - 256) 48 := by
  have : w.a.sp - word 640 + word 384 = w.a.sp - word 256 := by
    rw [word, word, word]
    bv_omega
  rw [this, show 384 + (w.a.depth - 640) = w.a.depth - 256 by omega]
  rfl

/-- The premises of the call. -/
theorem Passing.later (h : Passing j w back link k rs cost m heap)
    (C : ∀ v m, j.extra v.I m → AcceptCode (ground j v m) lib) (deep : 424 ≤ j.need)
    (A : LaterInput j.p j.pl.vm i prog program n wit count room w.I heap)
    (U : Unstarted j.ctx.flags n program nested) (small : n ≤ 16 ∧ program.length ≤ 40)
    (mark : nested = true → readLE heap (j.pl.vm + 82) 1 ≠ 0)
    (st : Stacked j.p w.I heap (j.pl.vm + 296) j.pl.main 1003 [x])
    (one : x.bytes = [UInt8.ofNat n]) (rich : j.H.charge 24 ≤ j.H.room heap) :
    LaterAsked (calling j w heap) lib (w.a.sp - word 640) (w.a.depth - 640)
      (btcdRV64EngineStepBase + word 768) prog program n x := by
  have deep' : j.need + 256 ≤ w.a.depth := h.ready.area.1
  have E : Engine j.p w.I j.ctx j.pl m := h.ready.holds.engine
  have area := later_area (w := w) (by omega)
  have own := owned_part (h.ready.holds.still (j.pl.vm + 384, 48) (.tail _ (.tail _ (.head _))))
    (off := 0) (k := 32) (show 0 + 32 ≤ 48 by decide)
  rw [show (j.pl.vm + 384, 48).1 + word 0 = j.pl.vm + 384 from BitVec.add_zero _] at own
  have fixed : Span w.I j.pl.vm 128 := E.fixed (j.pl.vm, 128) (.head _)
  have flags : readLE heap j.pl.vm 4 = Spend.flagWord j.ctx.flags :=
    (read_first (n := 128) (fun y hit => by
      obtain ⟨o, lt, rfl⟩ := hit.offset
      exact h.same _ (fixed.2 o lt)) (by have := E.read.1; omega) (by decide)).trans E.flags
  have bits := later_flags j.ctx.flags
  exact {
    code := fun m' same => C ⟨0, ⟨0, 0, []⟩, 0, w.st, w.a, w.g, fun y => w.I y ∨ False, w.conds,
      w.room⟩ m' (j.steady _ _ _ _ h.extra fun y mem => ⟨.inl mem, same y mem⟩)
    stage := by
      rw [area]
      exact h.stage.callee (by omega) (by omega) rfl
    deep := by omega
    even := by decide
    stored := ⟨E.read, E.lined.1, A.fields.1, A.program.1, A.fields.2.1, A.fields.2.2⟩
    fields := by
      rw [area]
      exact (own.after h.spent.grown).callee h.frames.frame (by omega) (by omega)
    small := ⟨⟨U.1, by omega⟩, by omega⟩
    flags := ⟨fixed, by
      change readLE heap j.pl.vm 4 &&& 8192 = 0
      rw [flags]
      exact bits.1⟩
    quiet := fun version size zero => by
      change readLE heap j.pl.vm 4 &&& 65536 = 0
      rw [flags]
      exact bits.2 (U.2 version size (by
        cases nested
        · rfl
        · exact absurd zero (mark rfl)))
    program := A.program.2
    stack := st
    item := ⟨_, one, by
      have all : ∀ k : Nat, k ≤ 16 → k ≠ 0 → UInt8.ofNat k ≠ 0 ∧ UInt8.ofNat k ≠ 0x80 := by
        decide +kernel
      exact all n small.1 U.1⟩
    rich := rich }

/-- The call of verifyWitnessProgram. -/
theorem Passing.accepts (h : Passing j w back link k (turnWords j.pl) cost m heap)
    (H : LaterAsked (calling j w heap) lib (w.a.sp - word 640) (w.a.depth - 640)
      (btcdRV64EngineStepBase + word 768) prog program n x) (deep : 424 ≤ j.need)
    (ret : r 1 = btcdRV64EngineStepBase + word 768) (stack : r 2 = w.a.sp - word 256)
    (thread : r 27 = w.g) (args : r 10 = j.pl.vm ∧ r 11 = wit ∧ r 12 = word count ∧
      r 13 = word room) :
    Served j.p lib (fun t => t.pc = btcdRV64EngineStepBase + word 768 ∧
      t.regs 2 = w.a.sp - word 256 ∧ t.regs 27 = w.g ∧ t.regs 10 = 0 ∧
      Passing j w back link k (turnWords j.pl) (cost + j.H.charge 24) m t.mem ∧
      (∀ x, Hits (j.pl.vm + 128, 24) x → t.mem x = heap x) ∧
      Stacked j.p w.I t.mem (j.pl.vm + 296) j.pl.main 1003 [x])
      ⟨btcdRV64VerifyWitnessProgramBase, r, heap⟩ := by
  have deep' : j.need + 256 ≤ w.a.depth := h.ready.area.1
  have at_ : w.a.sp - word 640 + word 384 = w.a.sp - word 256 :=
    congrArg StackArea.sp (later_area (w := w) (by omega))
  have up : w.a.sp - word 640 + word 392 = w.a.sp - word 256 + word 8 := by
    rw [← at_, BitVec.add_assoc]
    rfl
  refine (H.runs ret (stack.trans at_.symm) thread args).mono fun t ⟨⟨pc, sp, g, spent⟩, nil⟩ => ?_
  have held : Stacked j.p w.I t.mem (j.pl.vm + 296) j.pl.main 1003 [x] :=
    H.stage.same H.stack (by
      rw [show w.a.sp - word 640 + word 392 = w.a.sp - word 640 + word 384 + word 8 by
        rw [BitVec.add_assoc]; rfl] at spent
      exact spent) (by dsimp only; decide)
  rw [at_, up] at spent
  have wide : GoSpent j.H (w.a.sp - word 256) (slots (w.a.sp - word 256) :: []) (j.H.charge 24)
      heap t.mem := GoSpent.mono spent fun q mem => by
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨_, .head _, 0, (BitVec.add_zero _).symm, show 0 + 32 ≤ 40 by decide⟩
  have done := h.called .none wide nofun
  exact ⟨pc, sp.trans at_, g, nil, { done with spent := late_spread done.spent },
    h.head_kept .none wide nofun, held⟩

end BtcLean.Impl.ISA.RV64.Loop
