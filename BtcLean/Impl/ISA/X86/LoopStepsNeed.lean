import BtcLean.Impl.ISA.X86.LoopPlugged
import BtcLean.Impl.ISA.X86.LoopStep

/-!
  # Step in one script of btcd's loop on x86-64

  Checked claims:
  * Step does what the Script rule says for each opcode of a script. The script runs under
    the legacy rules or under the rules of a version-zero witness program.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script

/-- The opcode proofs of all threads give what Step needs in one script. -/
theorem steps_need {j : Job} {lib : Library} {f : Fees} {ctx : SpendContext} {F : Nat}
    {mark : Word} (image : ∀ I m, j.extra I m → LoopImage j.p I m)
    (spend : ∀ I m, j.extra I m → SpendGiven j.p ctx j.pl.vm I m mark)
    (r : Runtime j.p lib j.H f) (user : Canonical j.p) (P : Prices j f)
    (ecdsa : j.ctx.sigVersion ≠ .tapscript)
    (witness : j.ctx.sigVersion = .witnessV0 → WitnessNeeds j lib f ctx)
    (checker : j.ctx.checker = ctx.signatureChecker none none)
    (list : j.pl.count < 2 ^ 63 ∧ (j.pl.table + word (24 * j.pl.index)).toNat % 8 = 0)
    (more : ∀ n ≤ 29, j.fee + (j.H.charge n + j.H.charge 24) ≤ F) :
    StepNeeds ((j.pay F).under 248) lib f.stack where
  code _ _ h := (image _ _ h).step
  error _ _ h := (image _ _ h).error r
  runs := execute_every (obligations image spend r user P ecdsa witness checker list more)
    fun _ _ h => (image _ _ h).executes
  deep := by
    have : 2200 + f.stack ≤ j.need := P.deep
    change 112 ≤ j.need + 248 ∧ f.stack ≤ j.need + 248
    omega
  few := list.1

end BtcLean.Impl.ISA.X86.Loop
