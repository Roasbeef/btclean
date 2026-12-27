import BtcLean.Impl.ISA.X86.EcdsaCall

/-!
  # The caching ECDSA verifier as a contract on x86-64

  The contract describes the verifier for a caller that does not see the
  entries of the signature cache. The verifier returns the verdict of the
  consensus rule. The proof with the machine code of the cache is separate.

  Checked claims:
  * Each call has an answer.
-/

namespace BtcLean.Impl.ISA.X86.CheckSig

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Script (SignatureCache)

/-- The return from the call `t` with the verdict `ok`. -/
structure EcdsaAnswer (ok : Bool) (t u : State) : Prop where
  /-- The caller goes on with its registers. -/
  site : CallSite (t.regs 4 + 8) t.fsBase t.regs (readLE t.mem (t.regs 4) 8) u
  /-- AL is the verdict. -/
  result : (u.regs 0).truncate 8 = if ok then 1#8 else 0#8
  /-- Only the stack below the caller changes. -/
  mem : Changes [belowCheck (t.regs 4 + 8)] t.mem u.mem

/-- The caching verifier for a caller that does not see the entries of the
cache at `place`. -/
def ecdsaAnswers (p : Permissions) (H : Heap (Data p)) (place : Word) (cache : SignatureCache) :
    Library where
  ready t := ∃ S base sp checker a mine k key digest body,
    EcdsaCall p H place cache S base sp checker a mine k key digest body t
  reply t u := EcdsaAnswer (ecdsaVerdict t) t u

/-- There is an answer to each call. -/
theorem ecdsaAnswers_live (p : Permissions) (H : Heap (Data p)) (place : Word)
    (cache : SignatureCache) (t : State) : ∃ u, (ecdsaAnswers p H place cache).reply t u := by
  refine ⟨{
    pc := readLE t.mem (t.regs 4) 8
    regs := fun j => if j = 4 then t.regs 4 + 8
      else if j = 0 then (if ecdsaVerdict t then 1 else 0)
      else if j = dfSlot then 0 else t.regs j
    flags := t.flags
    mem := t.mem
    fsBase := t.fsBase }, ⟨rfl, rfl, fun j mem => ?_, rfl, ?_⟩, ?_, .refl⟩
  · simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · simp [State.directionFlag, dfSlot]
  · change BitVec.truncate 8 (if ecdsaVerdict t then 1#64 else 0#64) = _
    cases ecdsaVerdict t <;> rfl

end BtcLean.Impl.ISA.X86.CheckSig
