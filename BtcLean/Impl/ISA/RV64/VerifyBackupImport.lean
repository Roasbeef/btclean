import BtcLean.Impl.ISA.RV64.VerifyBackupDup
import BtcLean.Impl.ISA.RV64.VerifyKeyHashImport

/-!
  # Retaining the resolved RV64 fill import across OP_DUP

  The dispatch and subsequent allocator call still need the original
  executable stub and its eight-byte target. The flag argument can
  change without changing either address.

  Checked claims:
  * Every reached duplicate preserves the stub and its resolved slot.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open VerifyWitness (sp allocate)
open VerifySequencePool (permissions respond)

set_option maxRecDepth 65536

open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open Verify

variable {r : Nat → Word} {m heap : Memory} {s t : State}
  {slot src buf a : Word} {xs : List UInt8} {n : Nat}
open VerifySequenceFixture (frames live bounded kept outside)
open VerifyWitness (low away fill)
open SequencePool (headers Earlier)
open StackItems (Items)
open BtcLean.Script (Flags)

variable {sig pk : List UInt8} {flags : Flags} {tokens : List Script.Token}
  {array ptr address : Word} {capacity : Nat} {items : Items}
  {signature key : Script.Token}
open StackItems (withRegion withItems Owned)
open Eval.Payload.Sequence (protect retain)
open VerifySequencePool (access)
open SequencePool (reader payload Reserved)

variable {cap d count : Nat}

open VerifySequenceFixture (range regs)

variable [supplied : Core.CallerMemory (BitVec 64)]
  {rest hash : List UInt8} {op : UInt8}

variable {u v w : State} {fresh : Word}

/-- A reached duplicate retains the linker's memset target and
the executable import for either setting of the P2SH bit. -/
theorem Duplicated.imported
    (h : Duplicated s hash signature key ptr address array fresh w)
    (lock : LockCall flags sig pk signature key ptr address s)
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
