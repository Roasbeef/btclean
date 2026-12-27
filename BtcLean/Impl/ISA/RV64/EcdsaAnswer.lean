import BtcLean.Impl.ISA.RV64.CoreEcdsaCall

/-!
  # The caching ECDSA verifier as a contract on RV64

  The contract describes the verifier for a caller that does not see the
  entries of the signature cache. The verifier returns the verdict of the
  consensus rule. The proof with the machine code of the cache is separate.

  Checked claims:
  * Each call has an answer.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSpend

open BtcLean.Impl.Btcd.RiscV (Word Memory State put)
open BtcLean.Script (SignatureCache)

/-- The return from the call `t` with the verdict `ok`. -/
structure EcdsaAnswer (ok : Bool) (t u : State) : Prop where
  /-- The caller goes on with its registers. -/
  site : CallSite (t.regs 2) t.regs (t.regs 1) u
  /-- A0 is the verdict. -/
  result : u.regs 10 = if ok then 1 else 0
  /-- Only the stack below the caller changes. -/
  mem : Changes [belowCheck (t.regs 2)] t.mem u.mem

/-- The caching verifier for a caller that does not see the entries of the
cache at `place`. -/
def ecdsaAnswers (p : Permissions) (H : Heap (Data p)) (place : Word) (cache : SignatureCache) :
    Library where
  ready t := ∃ S base cell sp checker a mine k key digest body,
    EcdsaCall p H place cache S base cell sp checker a mine k key digest body t
  reply t u := EcdsaAnswer (ecdsaVerdict t) t u

/-- There is an answer to each call. -/
theorem ecdsaAnswers_live (p : Permissions) (H : Heap (Data p)) (place : Word)
    (cache : SignatureCache) (t : State) : ∃ u, (ecdsaAnswers p H place cache).reply t u :=
  ⟨⟨t.regs 1, put t.regs 10 (if ecdsaVerdict t then 1 else 0), t.mem⟩, ⟨rfl, rfl, fun j mem => by
    have : j ≠ 10 := by rintro rfl; exact absurd mem (by decide)
    simp [put, this]⟩, by simp [put], .refl⟩

end BtcLean.Impl.ISA.RV64.CoreSpend
