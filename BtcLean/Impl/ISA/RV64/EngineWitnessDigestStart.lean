import BtcLean.Impl.ISA.RV64.EngineWitnessDigestLayout
import BtcLean.Impl.ISA.RV64.EngineWitnessLock

/-!
  # RV64 OP_HASH160 on the digest layout

  The larger caller has the same transaction slots, stack
  boundaries and runtime. The proof reuses the two-push
  transition to the same charged handler entry.

  Checked claims:
  * The selected caller reaches the checked hash pop and allocation.
  * The received request carries the original key and descriptor argument.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

/-- The original caller retains all linked segments with a zero fallback. -/
theorem stock (valid : i < count) (fit : count ≤ 2 ^ 21)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20) :
    Segment.Installed (DigestLayout.memory i count sig (Script.payToPubKeyHashScript h))
      (DigestLayout.parts i count sig (Script.payToPubKeyHashScript h)) :=
  .stock (DigestLayout.ordered valid fit (unlock.pairLength.trans (by decide))
    ((keyHashLength size).le.trans (by decide)))

/-- The actual request follows the constructor, DUP and charged OP_HASH160.
The reached handler retains its original transaction and both script headers. -/
theorem reachDigestHolding {initial : Memory}
    (valid : i < count) (fit : count ≤ 2 ^ 21)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20)
    (ok : Segment.Installed initial
      (DigestLayout.parts i count sig (Script.payToPubKeyHashScript h))) :
    ∃ s w, HashRunAt initial
      i sig h signature key s ∧ AtRequest sig signature key s w ∧
      FromConstructor initial i sig h s.mem := by
  let pk := Script.payToPubKeyHashScript h
  let m := initial
  have sigSmall := unlock.pairLength.trans (by decide : 1050 ≤ 10000)
  have start : pk = 118 :: 169 :: 20 :: (h ++ [136, 172]) := keyHashEncoding size
  have pkSize : pk.length = 25 := keyHashLength size
  have pkSmall : pk.length ≤ 10000 := by omega
  have prior := DupLayout.ordered valid fit sigSmall pkSmall
  let e := DigestLayout.entryIn ok valid fit
  obtain ⟨env, support⟩ := DigestLayout.setupIn ok
  have image := DigestLayout.imageIn ok
  have first := Split.parsed (data := 0xc000) (by decide) (by decide)
    (SplitFixture.unlockingIn ok) unlock.parses sigSmall
  have second := Split.parsed (data := 0x9000) (by decide) (by decide)
    (SplitFixture.lockingIn ok) (keyHashParses size) pkSmall
  have images : Images permissions live old m :=
    ⟨DigestLayout.reloadIn ok 29 rfl (text 27 rfl (by decide +kernel)),
      DigestLayout.reloadIn ok 30 rfl (text 28 rfl (by decide +kernel)),
      DigestLayout.reloadIn ok 28 rfl (text 26 rfl (by decide +kernel))⟩
  have drop : DropImages permissions live old m :=
    ⟨DigestLayout.reloadIn ok 42 rfl (text 35 rfl (by decide +kernel)),
      DigestLayout.reloadIn ok 18 rfl (text 22 rfl (by decide +kernel)),
      DigestLayout.reloadIn ok 11 rfl (text 18 rfl (by decide +kernel)),
      DigestLayout.reloadIn ok 55 rfl (descriptor 43 rfl (by decide +kernel))⟩
  have code : Loaded live old m btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode
      (TextAccess permissions btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size) :=
    DigestLayout.reloadIn ok 26 rfl (text 24 rfl (by decide +kernel))
  have jump : Loaded live old m btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode
      (TextAccess permissions btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size) :=
    DigestLayout.reloadIn ok 37 rfl (text 30 rfl (by decide +kernel))
  obtain ⟨s, u, ret, via, step, before, t, trace, ready, original, top, copy, ctrl, _⟩ :=
    reachOnHolding (i := i) (count := count) (pk := pk) (rest := 20 :: (h ++ [136, 172]))
      unlock sigSmall start pkSize e rfl rfl env support (DigestLayout.guardIn ok)
      image first second
      images drop code jump
      (DigestLayout.reloadIn ok 43 rfl (DupLayout.helper prior))
  rw [pkSize] at second
  obtain ⟨w, run, post⟩ := toHashAt (h := h) ret via step before trace ready original top copy
    ctrl.1 env images image second code jump size
  have handler := run.handler (DigestLayout.codeIn ok 35 rfl (by decide +kernel))
  obtain ⟨out, req⟩ := run.request handler
    (DigestLayout.reloadIn ok 41 rfl (text 34 rfl (by decide +kernel)))
    env.jump (DigestLayout.guardIn ok)
  have held : FromConstructor initial i sig h t.mem := ⟨s, ret, ctrl.2⟩
  exact ⟨w, out, run, req, held.hash post⟩

/-- The larger layout reaches the allocation entry with the same engine
and first two scripts as the earlier caller. -/
theorem reachDigestIn {initial : Memory}
    (valid : i < count) (fit : count ≤ 2 ^ 21)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20)
    (ok : Segment.Installed initial
      (DigestLayout.parts i count sig (Script.payToPubKeyHashScript h))) :
    ∃ s w, HashRunAt initial
      i sig h signature key s ∧ AtRequest sig signature key s w := by
  obtain ⟨s, w, run, req, _⟩ := reachDigestHolding valid fit unlock size ok
  exact ⟨s, w, run, req⟩

/-- The original caller specializes this path to its initial memory. -/
theorem reachDigest (valid : i < count) (fit : count ≤ 2 ^ 21)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20)
    (ok : Segment.ordered 0
      (DigestLayout.parts i count sig (Script.payToPubKeyHashScript h)) = true) :
    ∃ s w, HashRunAt (DigestLayout.memory i count sig (Script.payToPubKeyHashScript h))
      i sig h signature key s ∧ AtRequest sig signature key s w :=
  reachDigestIn valid fit unlock size (.stock ok)

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
