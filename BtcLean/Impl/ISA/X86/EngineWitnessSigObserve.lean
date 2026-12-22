import BtcLean.Impl.ISA.X86.EngineWitnessSigNil

/-!
  # PopBool after the x86-64 nil CHECKSIG result

  Checked claims:
  * The selected caller supplies the condition, Boolean pop and
    indexed removal code at the original addresses.
  * DropN and the checked final condition reach a false result
    with an empty stack and a nil pop error.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment old live window separate outside initial)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

open BtcLean.Impl.ISA.RV64.NewEngine (Loaded SliceAt)

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {v out : State} {m : Memory}

open BtcLean.Impl.Btcd.RiscV (storeLE readLE_store64)
open BtcLean.Impl.ISA.Scan (Framed)

open BtcLean.Impl.ISA.RV64.EngineWitness (prior priorSpan)

variable {z s t u w y result : State} {left right heap : Memory}

variable {body : TxBody} {input : TxIn}

variable {method : UInt8} {b d q r a c p e : State} {scratch temp : Memory}
open BtcLean.Impl.ISA.RV64.EngineWitness (low interval)
open BtcLean.Impl.ISA.RV64 (Span)


variable {f last : State}


/-- The verifier image includes all three methods needed by the
final stack condition. -/
theorem terminalImages
    (ok : Segment.Installed m (DigestLayout.parts i count sig (Script.payToPubKeyHashScript h))) :
    CheckImages permissions live old m :=
  ⟨DigestLayout.codeIn ok 22 rfl (by decide +kernel),
    DigestLayout.codeIn ok 38 rfl (by decide +kernel),
    DigestLayout.codeIn ok 39 rfl (by decide +kernel)⟩

/-- R8 carries the original flag word and all other arguments come
from the same input index and locking script. -/
def sigRegisters (i : Nat) (pk : List UInt8) (bits : Word) (j : Nat) : Word :=
  if j = 8 then bits else Split.regs i pk j

/-- Setting R8 to zero preserves every original clear-flag register. -/
theorem sigRegisters_clear (i : Nat) (pk : List UInt8) :
    sigRegisters i pk 0 = Split.regs i pk := by
  funext j
  by_cases eq : j = 8
  · subst j
    rfl
  simp [sigRegisters, eq]

/-- The final Step and condition check pop the actual empty slice
without reading through its nil data pointer. -/
theorem SigStep.observeWith {bits : Word}
    (state : SigStep m i sig h s e f last
      (sigRegisters i (Script.payToPubKeyHashScript h) bits) bits)
    (clean : ((bits.truncate 32).zeroExtend 64).getLsbD 5 = false)
    (ok : Segment.Installed m (DigestLayout.parts i count sig (Script.payToPubKeyHashScript h)))
    (ctx : ParseInput permissions live m old 0x6000 0x9000 (word 25)
      (Script.payToPubKeyHashScript h)) (size : h.length = 20) :
    ∃ t, ViaConversion permissions (prior 5) respond (btcdAMD64DropNBase + 76)
      28 0xad7d6f 46 last t ∧ Observed live m old 0 (window 0) 0x7318 0x5000 0x6000 0 t := by
  let r := sigRegisters i (Script.payToPubKeyHashScript h) bits
  obtain ⟨start, ret, _⟩ := state.fixed
  have clear := (objectsClear ret apart).1
  obtain ⟨_, _, _, _, success⟩ := ret
  have env := DigestLayout.setupIn ok
  have images := DigestLayout.executeCodeIn ok
  have image := DigestLayout.parserIn ok
  have drop := DigestLayout.dropCodeIn ok
  have checks := terminalImages ok
  have arrival := state.dropWith (returnedFrame success).engine env images ctx
  have ctx' : ParseInput permissions live m old (r 14) (r 0) (r 1)
      (Script.payToPubKeyHashScript h) := by
    have cap : r 1 = word 25 := congrArg word (keyHashLength size)
    rw [cap]
    exact ctx
  obtain ⟨v, via, cond⟩ := (state.nilDataWith clean).lockingConditionAt (r := r)
    (ordinal := 5) (sig := sig) (by decide) state.leave.saved (Relation.ReflTransGen.refl)
    arrival success
    env images image ctx' clear stackClear (separate (by decide) (by decide) (by decide))
    drop dropLive (conversion last)
  have parser := frameAccess image ctx'
  obtain ⟨_, w, path, removed⟩ := cond.removeLength (by decide) success env checks parser
    clear (separate (by decide) (by decide) (by decide)) stackClear
  have nil : Removed live m v.mem old 0 (window 0) 0x7318 0x5000 0x6000 0 0 0 w := removed
  obtain ⟨_, t, run, _, final, observed⟩ := nil.empty (r := r) env checks parser
  exact ⟨t, via.append (path.trans (run.tail final)), observed⟩

/-- Clear flags let the condition check pop the final empty slice. -/
theorem SigStep.observe (state : SigStep m i sig h s e f last)
    (ok : Segment.Installed m (DigestLayout.parts i count sig (Script.payToPubKeyHashScript h)))
    (ctx : ParseInput permissions live m old 0x6000 0x9000 (word 25)
      (Script.payToPubKeyHashScript h)) (size : h.length = 20) :
    ∃ t, ViaConversion permissions (prior 5) respond (btcdAMD64DropNBase + 76)
      28 0xad7d6f 46 last t ∧ Observed live m old 0 (window 0) 0x7318 0x5000 0x6000 0 t := by
  exact SigStep.observeWith (bits := 0) (s := s) (e := e) (f := f)
    (by rw [sigRegisters_clear]; exact state) (by decide) ok ctx size

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
