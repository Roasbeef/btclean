import BtcLean.Impl.ISA.X86.LoopStepsNeed
import BtcLean.Impl.ISA.X86.MultisigTapscript
import BtcLean.Impl.ISA.X86.TapAddFollows
import BtcLean.Impl.ISA.X86.TapCheckFollows

/-!
  # All opcodes of btcd's x86-64 script loop in a tapscript

  A tapscript has its own signature opcodes. They check BIP340 signatures and
  charge a budget, and OP_CHECKMULTISIG is an error. All other opcodes run the
  same code as in the older scripts.

  Checked claims:
  * With one image, one library, the transaction and enough stack and heap,
    every obligation of the loop holds for a tapscript.
  * Step does what the Script rule says for each opcode of a tapscript.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Script (SpendContext)

variable {j : Job} {lib : Library} {f : Fees} {ctx : SpendContext} {F e fee most : Nat}
  {mark sc : Word} {annex : Option (List UInt8)} {leaf : Hash256}

/-- opcodeCheckMultiSig fails for both of its opcodes. -/
theorem tapMulti_plug {op : UInt8} (image : ∀ I m, j.extra I m → LoopImage j.p I m)
    (r : Runtime j.p lib j.H f) (P : Prices j f) (tap : j.ctx.sigVersion = .tapscript) :
    Follows j lib btcdAMD64OpCheckMultiSigBase op
      (Script.Interpreter.checkMultiSig j.ctx false) := by
  have small := P.small 0 (by decide)
  have deep := P.deep
  exact checkMultiSig_refuses tap
    (fun I m h => (image I m h).signing.opcode _ (by simp [Multisig.texts]))
    (fun I m h => (image I m h).error r) (by omega) (by omega)

/-- The opcodes that read the transaction do what the Script rule says in a tapscript. -/
theorem tap_plug (image : ∀ I m, j.extra I m → LoopImage j.p I m)
    (spend : ∀ I m, j.extra I m → SpendGiven j.p ctx j.pl.vm I m mark sc)
    (r : Runtime j.p lib j.H f) (P : Prices j f)
    (needs : TapNeeds j lib f.stack e fee most ctx annex leaf)
    (op : UInt8) (fn : Word) (site : (op.toNat, fn) ∈ checkSites) :
    Handles j lib fn opcodeArgs op := by
  have small := P.small 0 (by decide)
  have deep := P.deep
  have times : j.ctx.checker.checkLockTime = ctx.checkLockTime ∧
      j.ctx.checker.checkSequence = ctx.checkSequence := by
    rw [needs.checker]
    exact ⟨rfl, rfl⟩
  have time {base : Word} {code : Array (BitVec 8)} (mem : (base, code) ∈ loopTexts) :
      Timelock.Known j lib f.stack ctx base code := fun _ _ given =>
    have h := image _ _ given.extra
    ⟨h.text mem, h.number r, (spend _ _ given.extra).time times⟩
  simp only [checkSites, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at site
  rcases site with ⟨name, rfl⟩ | ⟨name, rfl⟩ | ⟨name, rfl⟩ | ⟨name, rfl⟩ | ⟨name, rfl⟩ <;>
    obtain rfl := byte_name name
  · exact CheckSigLoop.checkSig_runs (TapCheck.tapCheck_follows needs)
  · exact Multisig.checkMultiSig_runs (tapMulti_plug image r P needs.tap)
  · exact Timelock.checkLockTimeVerify_runs (time (by simp [loopTexts])) (by omega) (by omega)
  · exact Timelock.checkSequenceVerify_runs (time (by simp [loopTexts])) (by omega) (by omega)
  · exact TapCheck.tapAdd_runs needs

/-- Every obligation of the loop holds for a tapscript. -/
theorem tap_obligations (image : ∀ I m, j.extra I m → LoopImage j.p I m)
    (spend : ∀ I m, j.extra I m → SpendGiven j.p ctx j.pl.vm I m mark sc)
    (r : Runtime j.p lib j.H f) (user : Canonical j.p) (P : Prices j f)
    (needs : TapNeeds j lib f.stack e fee most ctx annex leaf)
    (more : ∀ n ≤ 29, j.fee + (j.H.charge n + j.H.charge 24) ≤ F) :
    Obligations ((j.pay F).under 56) lib f.stack :=
  have le : j.fee ≤ F := (Nat.le_add_right _ _).trans (more 0 (by decide))
  obligations_of image r user P more
    (tap_plug (j := (j.pay F).under 56) image spend r (P.raise le) (needs.raise le))
    (TapCheck.tapCheck_follows needs) (tapMulti_plug image r P needs.tap)

/-- Step does what the Script rule says in a tapscript. -/
theorem tap_steps (image : ∀ I m, j.extra I m → LoopImage j.p I m)
    (spend : ∀ I m, j.extra I m → SpendGiven j.p ctx j.pl.vm I m mark sc)
    (r : Runtime j.p lib j.H f) (user : Canonical j.p) (P : Prices j f)
    (needs : TapNeeds j lib f.stack e fee most ctx annex leaf) (few : j.pl.count < 2 ^ 63)
    (more : ∀ n ≤ 29, j.fee + (j.H.charge n + j.H.charge 24) ≤ F) :
    StepNeeds ((j.pay F).under 248) lib f.stack :=
  steps_of image r P few (tap_obligations image spend r user P needs more)

end BtcLean.Impl.ISA.X86.Loop
