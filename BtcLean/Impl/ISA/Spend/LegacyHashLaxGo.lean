import BtcLean.Impl.ISA.Spend.LegacyHashLaxVerdicts
import BtcLean.Impl.ISA.Spend.KeyHashMatchedGo

/-!
  # Both btcd returns for maximum-length lax signatures

  The matched key reaches the original verifier on both targets.
  The parse service receives the entire body before the method
  byte. A successful parse uses the selected signing path.

  Checked claims:
  * Both signed examples return nil and both parser failures return errors.
-/

namespace BtcLean.Impl.ISA.Spend.LegacyHashExample

open BtcLean.Secp256k1 BtcLean.Script KeyHashFixture Core.SecpParse

variable {encode : Point → Vector UInt8 64} {sig : Nat → Nat → Vector UInt8 64}

set_option maxRecDepth 65536

/-- Both returned states record the actual parser or signature path
and the Go error result for the same maximum-length signature. -/
def LaxGo (f : Fixture) (method : UInt8) (ok : Bool) : Prop :=
  LaxExample f method ok ∧
  ∃ rv x, GoResult f.tx 2 f.input f.hash f.signature f.key method ok rv x ∧
    rv.pc = 0x5000 ∧ x.pc = 0x5000 ∧
    (rv.regs 10 == 0) = ok ∧ (x.regs 0 == 0) = ok ∧
    (if ok then
       if Sighash.isSingle method.toUInt32 ∧ f.tx.body.outputs.val.length ≤ 2 then
         RVExecutePath f.tx 2 f.input f.hash f.signature f.key method true rv ∧
         XExecutePath f.tx 2 f.input f.hash f.signature f.key method true x
       else
         RVOrdinaryPath f.tx 2 f.input f.hash f.signature f.key method true rv ∧
         XOrdinaryPath f.tx 2 f.input f.hash f.signature f.key method true x
     else
       RVParseExit f.tx 2 f.input f.hash false rv ∧ XParseExit f.tx 2 f.input f.hash false x)

/-- The clear-flags btcd caller takes the measured signature path
on success and returns before signing on these two parser failures. -/
theorem LaxExample.go {f : Fixture} {method : UInt8} {ok : Bool}
    (h : LaxExample f method ok) : LaxGo f method ok := by
  refine ⟨h, ?_⟩
  obtain ⟨⟨_, weight, member⟩, ordered, spent, good, _, last, _, parsed, result⟩ := h
  have calls := agree_matched_go_of_weight weight member ordered f.selected spent f.seq
    f.pk f.size f.same
  rw [result] at calls
  obtain ⟨actual, read, _, rv, x, ret, pc, pc', nilR, nilX⟩ := calls
  rw [Option.some.inj (read.symm.trans last)] at ret
  refine ⟨rv, x, ret, pc, pc', nilR, nilX, ?_⟩
  have paths := ret.paths
  rw [GoPaths, good, parsed] at paths
  cases ok <;> simpa only [and_self, Bool.false_eq_true, and_false, ↓reduceIte] using paths

/-- At both public calls, the two long signatures return nil.
An overflowing scalar and a malformed length return parser errors. -/
theorem lax_go_returns :
    LaxGo laxAll 1 true ∧ LaxGo laxSingle 0x83 true ∧
    LaxGo laxOrder 1 false ∧ LaxGo laxMalformed 0x83 false := by
  obtain ⟨a, b, c, d⟩ := lax_examples
  exact ⟨a.go, b.go, c.go, d.go⟩

end BtcLean.Impl.ISA.Spend.LegacyHashExample
