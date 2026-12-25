import BtcLean.Impl.ISA.X86.GoStage
import BtcLean.Impl.ISA.X86.KeyPathEnter
import BtcLean.Impl.ISA.X86.KeyPathSeat
import BtcLean.Impl.ISA.X86.WitnessStartErrors

/-!
  # A Taproot spend without a witness on x86-64

  BIP341 needs a witness with an item. The function verifyWitnessProgram tests
  this before anything else that depends on the witness.

  Checked claims:
  * For a version-one program of 32 bytes and an empty witness, the function
    returns an error that is not nil. It changes only its frame.
-/

namespace BtcLean.Impl.ISA.X86.WitnessTap

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.ScriptHash (Inner inner)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Loop (ErrorCode Fills)
open BtcLean.Impl.ISA.X86.WitnessKeyPath (InVerify Seat keyEnter keyRoute verify)
open BtcLean.Impl.ISA.X86.WitnessStart (Ends fails layout)

set_option maxRecDepth 32768

/-- The error value for a witness without items. -/
theorem vacant_fills : Fills verify btcdAMD64VerifyWitnessProgram layout 1509 1573 352 := by
  start_fill

/-- Its return. -/
theorem vacant_ends : Ends 1573 := by start_end

variable {p : Permissions} {lib : Library} {H : GoHeap} {I : Word → Prop} {start : Memory}
  {sp g vm wit cap prog : Word} {depth d : Nat} {s : State} {l : BtcLean.Impl.ISA.Segwit.Fields}

/-- An empty witness takes the function to the error. -/
theorem vacant {first : Memory}
    (code : Linked p I start (verify, btcdAMD64VerifyWitnessProgram))
    (h : InVerify p H sp g depth I start first (Runs (verify + 1428) sp g) l 0 s)
    (none : s.regs 1 = 0) :
    CheckedArrives p s fun u => Runs (verify + word 1509) sp g u ∧ u.mem = s.mem := by
  have run := h.run
  refine from_pc run.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  go_step text 1509 run [none]
  rw [ite_eq_left (by decide)]
  exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, run.stack, run.thread, run.low, run.high⟩, rfl⟩

/-- Every run without a witness returns an error. -/
theorem emptyRun
    (enter : GoEnter p H depth 40 verify btcdAMD64VerifyWitnessProgram I start s)
    (code : Linked p I start (verify, btcdAMD64VerifyWitnessProgram)) (user : Canonical p)
    (error : ErrorCode p lib H d I start) (cached : writerAssert.Cached p H s.mem)
    (own : Seat p H ⟨s.regs 4, depth, 40⟩ I vm s.mem) (room : 392 + d ≤ depth)
    (entry : s.regs 0 = vm ∧ s.regs 3 = wit ∧ s.regs 1 = 0 ∧ s.regs 7 = cap)
    (program : readLE s.mem (vm + 392) 8 = prog ∧ readLE s.mem (vm + 400) 8 = 32)
    (some_ : prog ≠ 0) (version : readLE s.mem (vm + 384) 8 = 1)
    (plain : readLE s.mem (vm + 82) 1 = 0) (active : readLE s.mem vm 4 &&& 65536 ≠ 0)
    (left : H.charge 24 ≤ H.room s.mem) :
    Served p lib (fun t => Back s t ∧
      GoEffect p writerAssert H (s.regs 4) ([] ++ [(s.regs 4 + 8, 32)]) (H.charge 24) s.mem t.mem ∧
      t.regs 0 ≠ 0) s := by
  obtain ⟨r0, r3, r1, r7⟩ := entry
  obtain ⟨sp, down, run, b, close⟩ := Stage.place (L := layout) (d := depth - 384)
    (rs := []) enter (by dsimp only; omega) (by decide)
  have f : GoFrame p H ⟨sp, depth - 384, 424⟩ (s.regs 14) I s.mem s.mem := b.kept.frame.rebase
  have own1 : Seat p H ⟨sp, depth - 384, 424⟩ I vm s.mem := by
    subst down
    exact own.callee enter.frame (k := 384) (by dsimp only; omega) (by dsimp only; omega)
  have link : readLE s.mem (sp + word 384) 8 = readLE s.mem (s.regs 4) 8 :=
    b.kept.holds _ (List.mem_singleton_self _)
  have wide : ∀ x, I x → I x ∨ Inner vm 440 x := fun _ => .inl
  have now := code.now enter.frame
  have codeV : Linked p (fun x => I x ∨ Inner vm 440 x) s.mem
      (verify, btcdAMD64VerifyWitnessProgram) := ⟨code.1, code.2.1.mono wide, now⟩
  have begin_ : InVerify p H sp (s.regs 14) (depth - 384) (fun x => I x ∨ Inner vm 440 x) s.mem
      s.mem (Runs verify (sp + word 384) (s.regs 14)) [(384, 8, readLE s.mem (s.regs 4) 8)] 0 s :=
    ⟨run, own1.fix f, .refl, List.forall_mem_singleton.mpr link,
      List.forall_mem_singleton.mpr (by dsimp only; omega), cached⟩
  have input : Span (fun x => I x ∨ Inner vm 440 x) vm 440 := by
    have h := inner (I := I) (off := 0) (size := 440) own.read.1 (by decide)
    rwa [show vm + word 0 = vm from BitVec.add_zero _] at h
  refine .block (keyEnter (n := 0) user codeV begin_ r0 r3 r1 r7) fun t ⟨ht, t0, _, t1⟩ => ?_
  refine .block (keyRoute user codeV ht t0 own.read input program some_ version plain active)
    fun u ⟨hu, _, u1⟩ => ?_
  refine .block (vacant codeV hu (u1.trans t1)) fun v ⟨run, same⟩ => ?_
  have k : Kept p H layout sp (s.regs 14) (depth - 384) I start s.mem
      [(384, 8, readLE s.mem (s.regs 4) 8)] 0 v.mem := by
    rw [same]
    exact b.kept.step (rs := WitnessKeyPath.verifyArea) hu.locals.effect (of_decide_eq_true rfl)
      (by decide)
  refine fails code error user vacant_fills vacant_ends (by decide) enter.canonical (by omega) k
    run (by omega) fun w run bad k => ?_
  have ⟨back, effect⟩ := close (b.turn k) run
  rw [Nat.zero_add] at effect
  exact .done ⟨back, effect.weaken (by omega), bad⟩

end BtcLean.Impl.ISA.X86.WitnessTap
