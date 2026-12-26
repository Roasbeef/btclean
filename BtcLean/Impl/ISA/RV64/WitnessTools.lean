import BtcLean.Impl.ISA.RV64.SteadyCache
import BtcLean.Impl.ISA.RV64.WitnessServices

/-!
  # The segwit verifier with a steady assertion cache on RV64

  The hash call relies on the cache for type assertions of the Go runtime. A
  caller that follows this cache from the start of a script needs that no reply
  of a library damages it.

  Checked claims:
  * The tools stay available while their bytes do.
-/

namespace BtcLean.Impl.ISA.RV64.OpCheckSig

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.RV64.Digest (Service)

/-- The code and the services of the segwit verifier, and the cache. -/
structure WitnessTools (p : Permissions) (lib : Library) (H : GoHeap) (V : Service)
    (I : Word → Prop) (e fee : Nat) (m : Memory) : Prop
    extends WitnessServices p lib H V I e fee m where
  /-- The assertion cache stays valid. -/
  steady : SteadyCache p lib H

variable {p : Permissions} {lib : Library} {H : GoHeap} {V : Service} {m heap : Memory}
  {e fee : Nat} {I J : Word → Prop}

/-- The tools in a later memory, perhaps with more inputs. -/
theorem WitnessTools.now (tools : WitnessTools p lib H V I e fee m) (sub : ∀ x, I x → J x)
    (same : ∀ x, I x → heap x = m x) : WitnessTools p lib H V J e fee heap :=
  ⟨tools.toWitnessServices.now sub same, tools.steady⟩

end BtcLean.Impl.ISA.RV64.OpCheckSig
