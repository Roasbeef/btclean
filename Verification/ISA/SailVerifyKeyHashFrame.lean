import SailVerifyKeyHash
import BtcLean.Impl.ISA.RV64.VerifyKeyHashRest

/-!
  # Preserving the RV64 verifier images across key hashing

  The stack scratch and both receivers lie below executable code.
  The 20-byte result lies in a separate allocator region above code.

  Checked claims:
  * Every executable byte remains installed across any memory
    effect framed by the hash buffer and its temporaries.
  * A memory effect confined to the stack has the same property.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.SpendImages
open VerifySequencePool (Images permissions respond)
open VerifySequenceFixture (live regs)
open VerifyWitness (fill sp)
open VerifySplitFixture (memory)
open VerifySplitFixture.KeyHash
open CoreSequence (Across PairedPath PairedRun checked paired)

set_option maxRecDepth 65536

open VerifyWitness (away)
open Core.SequencePool (reader)
open Tokenizer (word)

/-- All authorized executable images survive the hash scratch,
its two receivers and the separately allocated output. -/
theorem loaded {m heap : Memory} (before : Loaded permissions Images m)
    (effect : HashFrame m heap) : Loaded permissions Images heap := by
  intro a code part
  obtain ⟨ex, mapped, cert⟩ := before a code part
  refine ⟨ex, ?_, cert⟩
  intro i hi
  let p := a + word i
  have bounds : permissions.executable p := ex.2.2 i hi
  have low := bounds.1
  have high := bounds.2.1
  have temp : DisjointRead 0x7000 3224 p 1 :=
    away ⟨by decide, by omega, .inl (by simp; omega)⟩
  have result : DisjointRead (reader 20) 20 p 1 :=
    away ⟨by decide, by omega,
      .inr (Nat.le_trans high (by decide))⟩
  have same := effect.byte temp result (i := 0) (by decide)
  exact Eq.trans (by simpa [p, word] using same) (mapped i hi)

/-- A service confined to the scratch and local temporaries preserves
all installed code without touching the output allocation. -/
theorem localFrame {m heap : Memory} (before : Loaded permissions Images m)
    (effect : Scan.Framed m heap 0x7000 3224) : Loaded permissions Images heap :=
  loaded before fun a n gap _ => effect a n gap

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.loaded
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.localFrame

end BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash
