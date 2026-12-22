import RattleEncodingInput
import RattleTrace
import BtcLean.Impl.ISA.TokenizerImages

/-!
  # Comparing two checked prefixes at their first service call

  The temporary fetch permission excludes only the entry byte of
  the service. Every step still checks the original memory and data
  permissions. Removing the extra condition recovers the same steps,
  states and processor runs under the original permissions.

  Checked claims:
  * Two such traces ending at the service have identical states.
  * Every checker input admits this comparison without a new premise.
-/

namespace BtcLean.Impl.ISA.X86.Rattle

set_option maxRecDepth 131072
set_option maxHeartbeats 1000000

open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.Btcd.RiscV (Word)

variable {p : RV64.Permissions} {s t u : State} {site sp : Word}
  {flags : BtcLean.Script.Flags} {sig : List UInt8}

/-- Erasing the extra fetch check leaves exactly the same step
under the original permissions. -/
theorem until_step (h : CheckedStep (callee p site) s t) : CheckedStep p s t := by
  obtain ⟨op, n, decode, pos, ex, allowed, done, user⟩ := h
  refine ⟨op, n, decode, pos, ⟨ex.1, fun i lt => ?_⟩, ?_, done, user⟩
  · exact ⟨(ex.2 i lt).1, (ex.2 i lt).2.1⟩
  cases op <;> exact allowed

/-- A trace with the added fetch check is an ordinary checked trace
from the same start to the same end. -/
theorem until_trace (h : CheckedTrace (callee p site) s t) : CheckedTrace p s t :=
  Relation.ReflTransGen.mono (fun _ _ step => until_step step) _ _ h

private theorem terminal (pc : s.pc = site) (step : CheckedStep (callee p site) s t) : False := by
  obtain ⟨_, _, _, pos, ex, _⟩ := step
  exact (ex.2 0 pos).2.2 (by simpa using pc)

private theorem deterministic (a : CheckedStep p s t) (b : CheckedStep p s u) : t = u := by
  obtain ⟨_, _, decode, _, _, _, done, _⟩ := a
  obtain ⟨_, _, second, _, _, _, last, _⟩ := b
  rw [decode] at second
  cases Option.some.inj second
  rw [done] at last
  exact Option.some.inj last

/-- Two prefixes from one initial state that both stop at the
first visit to a service agree on the full endpoint. -/
theorem first_call_unique
    (a : CheckedTrace (callee p site) s t) (b : CheckedTrace (callee p site) s u)
    (first : t.pc = site) (second : u.pc = site) : t = u := by
  induction a using Relation.ReflTransGen.head_induction_on with
  | refl =>
    rcases b.cases_head with eq | ⟨_, step, _⟩
    · exact eq
    exact (terminal first step).elim
  | head step _ ih =>
    rcases b.cases_head with rfl | ⟨_, other, tail⟩
    · exact (terminal second step).elim
    cases deterministic step other
    exact ih tail

/-- The linked checker does not overlap the conversion entry byte. -/
theorem checker_until_call
    (ex : UserSpan p.executable btcdAMD64CheckSignatureEncodingBase
      btcdAMD64CheckSignatureEncoding.size) :
    UserSpan (callee p btcdAMD64ConvTBase).executable btcdAMD64CheckSignatureEncodingBase
      btcdAMD64CheckSignatureEncoding.size := by
  apply callee_span ex
  intro i hi eq
  have low : btcdAMD64ConvTBase.toNat < btcdAMD64CheckSignatureEncodingBase.toNat := by decide
  have fit := ex.1
  have hit := congrArg BitVec.toNat eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega)] at hit
  omega

/-- The measured entry and all its data permissions suffice for the
same check with a stop at the conversion call. -/
theorem EncodingInput.until (h : EncodingInput p s sp flags sig) :
    EncodingInput (callee p btcdAMD64ConvTBase) s sp flags sig :=
  ⟨h.mapped, checker_until_call h.ex, h.pc, h.top, h.read, h.write, h.aligned, h.guard,
    h.slot, h.room, h.receiver, h.wordAligned, h.loaded, h.apart,
    ⟨h.bytes.access, h.bytes.source⟩, h.gap, h.nonempty, h.size, h.small, h.user⟩

#assert_axioms until_step
#assert_axioms until_trace
#assert_axioms first_call_unique
#assert_axioms checker_until_call
#assert_axioms EncodingInput.until

end BtcLean.Impl.ISA.X86.Rattle
