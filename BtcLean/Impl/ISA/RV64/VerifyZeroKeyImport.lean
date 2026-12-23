import BtcLean.Impl.ISA.RV64.VerifyBackupImport
import BtcLean.Impl.ISA.RV64.VerifyZeroKeyDup

/-!
  # The resolved fill import after duplicating the public key

  Checked claims:
  * The locking interpreter retains the fill target across DUP.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Core
open VerifyWitness (sp)
open VerifySequencePool (permissions)

set_option maxRecDepth 65536

open BtcLean.Impl.ISA.TokenizerImages
open Verify
open Eval.Payload.Initial (zeroKeyItems)
variable {s : State} {a : Word} {n : Nat}
open VerifySequenceFixture (frames kept)
open VerifyWitness (away fill)
open BtcLean.Script (Flags)
variable {sig pk : List UInt8} {flags : Flags} {array : Word} {signature : Script.Token}
open VerifySequenceFixture (regs)
variable [supplied : Core.CallerMemory (BitVec 64)]
  {rest hash : List UInt8} {op : UInt8}
variable {w : State} {fresh : Word}

/-- A reached duplicate retains the linker's memset target and
the executable import for either setting of the P2SH bit. -/
theorem ZeroKeyDuplicated.imported
    (h : ZeroKeyDuplicated s hash signature w)
    (lock : ZeroKeyLockCall flags sig pk signature s)
    (small : pk.length ≤ 10000) :
    Import permissions w.mem 0 sp (regs 15) fill := by
  have env := ((legacyInputs flags sig small).loaded (loaded small) frames gaps.write
    lock.keep).2.2.2
  obtain ⟨_, _, dst, _, _, _, _, data, status, _⟩ := lock.call
  have fields : Fields sp (regs 15) s.regs := ⟨.inr data, status⟩
  refine { env with
    text := h.images env.text env.exec ((kept (by decide +kernel)).mono moreLive)
    resolved := ?_ }
  have safe := env.stable
  have same := h.prior.field (a := 0 + coreRV64MemsetSlot) (n := 8)
    ((kept (by decide)).mono moreLive) (away (by decide)) ⟨safe.2.1, fields.outside safe⟩
    (by rw [dst]; exact away (by decide)) 0 8 (by decide)
  exact same.trans env.resolved

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
