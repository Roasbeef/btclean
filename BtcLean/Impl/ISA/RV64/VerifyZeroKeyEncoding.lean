import BtcLean.Impl.ISA.RV64.VerifyBackupEncodingResult
import BtcLean.Impl.ISA.RV64.VerifyZeroKeySigCall

/-!
  # Signature encoding beside an empty RV64 key

  The key vector is null, but the signature owns a payload. The builder,
  the deletion scan and the encoding test only dereference the signature.

  Checked claims:
  * The digest history keeps both vectors below the signature push buffer.
  * Every call with a nonempty signature reaches the strict DER failure or
    the linked ECDSA method, as the independent encoding rule selects.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core
open Core.SequencePool (headers)
open BtcLean.Script (Flags)

set_option maxRecDepth 65536

variable [supplied : Core.CallerMemory (BitVec 64)]
  {s w z call out : State} {sig hash signature key xs : List UInt8}
  {ptr address array fresh : Word} {flags : Flags}

/-- The null key contributes no byte. The signature, both headers and the
reader lie below the storage for the external signature push. -/
theorem KeyHash.EmptyHistory.beforeBuffer
    (origin : KeyHash.EmptyHistory sig hash signature key ptr address array fresh out)
    (sa : signature.length ≤ 520) (kb : key.length ≤ 520) :
    KeyHash.BeforeBuffer ptr address array signature key := by
  obtain ⟨_, _, _, _, earlier, arr, _⟩ := origin
  have early := earlier sa kb
  rw [arr]
  have held := (early.reserve (by decide : 20 ≤ 520)).array (by decide : 4 ≤ 2000)
  intro x hx
  have below := held x hx
  change x.toNat < 0x4000000 + 1024 * 2 ∨
    0x4200000 ≤ x.toNat ∧ x.toNat < 0x4500000 at below
  change x.toNat < 0x4600000
  omega

/-- With a nonempty signature the helper builds its push, deletes it from
the script code and takes the measured result of the encoding test. -/
theorem Flagged.ZeroKeySigCall.encoding (h : Flagged.ZeroKeySigCall flags hash xs s w z call)
    (signed : 0 < xs.length) (bound : xs.length ≤ 520)
    (space : KeyHash.BeforeBuffer (firstPtr xs) 0 (headers 4) xs [])
    (size : hash.length = 20) :
    ∃ site result,
      KeyHash.AtEncoding hash xs [] (firstPtr xs) 0 (headers 4) z call site
        (Flagged.lockingFrame flags s w) ∧
      Flagged.EncodingResult flags hash xs [] (firstPtr xs) 0 (headers 4) call site result := by
  obtain ⟨_, _, _, built⟩ := h.entry.push signed bound space h.saved.cell h.saved.key size
  obtain ⟨site, reached⟩ := built.encodingSite (Flagged.noConstantCode flags) size bound
  obtain ⟨_, _, fixed⟩ := reached.preserved bound
  have even : call.regs 1 &&& ~~~1 = call.regs 1 := by
    rw [h.entry.args.2.1]
    decide
  have proof := KeyHash.Bip66.checkOrReturn (flags := flags) reached.pc reached.live
    reached.memory h.entry.args.2.2.1 even fixed size bound
  refine ⟨site, ?_⟩
  unfold Flagged.EncodingResult
  split at proof <;> rename_i choice
  · obtain ⟨q, entered⟩ := proof
    exact ⟨q, reached, by rw [ite_eq_left choice]; exact entered⟩
  obtain ⟨q, rejected⟩ := proof
  exact ⟨q, reached, by rw [ite_eq_right choice]; exact rejected⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture
