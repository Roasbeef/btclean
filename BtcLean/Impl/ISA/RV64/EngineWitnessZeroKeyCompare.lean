import BtcLean.Impl.ISA.RV64.EngineWitnessZeroKeyNext
import BtcLean.Impl.ISA.RV64.EngineWitnessFlagEqual

/-!
  # Comparing the empty public key's digest on RV64

  The original constructor supplies both unlocking pushes. The three
  hash services may choose their scratch contents independently. Once
  the locking commitment has been pushed, the usual EQUALVERIFY path
  applies to the resulting stack.

  Checked claims:
  * The same execution reaches the empty key's SHA call, returns from
    HASH160 and tests the comparison against the locking script.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory State)
open Spend SpendImages
open RV64.NewEngine RV64.Execute

set_option maxRecDepth 65536

/-- Every choice of hash service scratch memories leads from the
constructed engine to the comparison of HASH160 of the empty item
with the original twenty-byte commitment. -/
theorem Constructed.compareZeroKey {m : Memory} {flags : Script.Flags} {i count : Nat}
    {sig hash : List UInt8} {signature : Script.Token} {op : UInt8} {s : State}
    (built : Constructed m flags i sig (Script.payToPubKeyHashScript hash) s)
    (ok : Segment.Installed m (DigestLayout.parts i count sig (Script.payToPubKeyHashScript hash)))
    (seq : ZeroKeyPush sig signature op) (size : hash.length = 20)
    (first second third : Memory) :
    ∃ u z a b c d e, ReturnedZeroKeyHash m sig hash signature op s u first second third z ∧
      ComparedHash m flags i sig hash signature ⟨op, []⟩ s z a b c d e := by
  obtain ⟨_, dup⟩ := built.duplicateZeroKey ok seq size
  obtain ⟨_, dispatch⟩ := dup.dispatch built ok size
  obtain ⟨_, _, entered⟩ := dispatch.digest ok
  obtain ⟨u, reached⟩ := entered.shaZeroKey ok
  obtain ⟨z, path⟩ := reached.finishHashZeroKey ok first second third
  obtain ⟨a, push⟩ := path.push built ok size
  obtain ⟨b, c, d, e, test⟩ := push.compare built ok size
  exact ⟨u, z, a, b, c, d, e, path, test⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness
