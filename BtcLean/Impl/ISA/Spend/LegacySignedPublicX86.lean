import BtcLean.Impl.ISA.Spend.KeyHashLegacyPathX86
import BtcLean.Impl.ISA.Spend.LegacySignedExecuteX86

/-!
  # Witnessing public x86-64 acceptance after a true signature

  Checked claims:
  * Choosing zero private scratch gives an actual signing path,
    selected checker, ECDSA response, one-byte item and final return.
  * The public caller sees a nil interface, a preserved true byte
    and an empty stack, agreeing with the independent Script rule.
-/

namespace BtcLean.Impl.ISA.Spend.LegacyHashExample

open BtcLean.Script KeyHashFixture BtcLean.Impl.Btcd.RiscV
open RV64.EngineWitness (old window)
open X86.EngineWitness.KeyHash

set_option maxRecDepth 32768

/-- The signed execution with concrete scratch choices links the
actual digest, three crypto arguments and reply to the returned state. -/
def SignedPath (out : X86.State) : Prop :=
  let w := signedSingle
  let sig := w.input.scriptSig.code.val
  let m := verifierMemory w.tx.body 2 w.input sig w.hash
  let scratch : Memory := fun _ => 0
  ∃ j y d e f r x s t k g a b h z,
    XDispatchPath w.tx 2 w.input w.hash w.signature 0x83 j y d ∧ SignedRecord d ∧
    SelectorAt d e ∧ CryptoAt d e f ∧ CryptoAccess f ∧ CryptoReadback d f ∧
    ecdsaValue f = scriptCheck .none signedCoins 2 w.tx ∧ ecdsaValue f = true ∧
    CryptoRequest f ∧ RemovalEntry r x j ∧ CryptoGrant scratch f s ∧
    CryptoReturned r s t ∧ t.regs 0 = 1 ∧ DispatchHandler a t w.signature ∧
    TrueRequest w.signature t k ∧ TrueGrant scratch k g ∧ TrueReady a g b ∧
    AcceptedKept t.mem b.mem ∧ TrueStep m 2 sig w.hash a b h z ∧ VerifierAccepted m z out

/-- The verified third input returns to the saved address and caller
with a nil interface, depth zero and the same true byte in memory. -/
theorem signedSingle_publicX86 :
    scriptCheck .none signedCoins 2 signedSingle.tx = true ∧
      ∃ out, SignedPath out ∧ out.pc = 0x5000 ∧ out.regs 4 = old + 208 ∧
        out.regs 5 = 0x7318 ∧ out.regs 14 = 0x6000 ∧ out.fsBase = 0 ∧
        out.regs 0 = 0 ∧ out.regs 3 = 0 ∧ out.mem acceptedPtr = 1 ∧
        readLE out.mem (window 0 + 296) 8 = 0 ∧ (out.regs 0 == 0) = true := by
  let scratch : Memory := fun _ => 0
  obtain ⟨j, y, d, reached, record, e, f, selector, crypto, access, bytes,
    check, accepted, request, reply⟩ :=
    XDispatchThrough.witness signedSingle_executeX86 signedSingle_fields.1.1
  obtain ⟨r, x, s, t, entry, grant, back, bit, k, ask, run⟩ := reply scratch
  obtain ⟨g, issued, a, b, h, z, caller, ready, kept, step, out, ret⟩ := run scratch
  refine ⟨signedSingle_accepts, out, ⟨j, y, d, e, f, r, x, s, t, k, g, a, b, h, z,
    reached, record, selector, crypto, access, bytes, check, accepted, request, entry, grant,
    back, bit, caller, ask, issued, ready, kept, step, ret⟩, ?_⟩
  obtain ⟨_, _, _, _, ⟨pc, sp, bp, g, fs, _, _, tag, value, depth, _, test⟩, one⟩ := ret
  exact ⟨pc, sp, bp, g, fs, tag, value, one, depth, test⟩

end BtcLean.Impl.ISA.Spend.LegacyHashExample
