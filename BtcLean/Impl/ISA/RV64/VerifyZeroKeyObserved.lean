import BtcLean.Impl.ISA.RV64.VerifyBackupCallerReads
import BtcLean.Impl.ISA.RV64.VerifyZeroKeyComplete

/-!
  # Reading the selected caller after the RV64 digest publication

  The scratch choices for the digest can change private memory.
  The verifier's transaction, checker and witness cursors stay outside
  the written slots and both digest receiver regions.

  Checked claims:
  * Every digest return preserves the original checker and witness comparison.
  * A subsequent locking frame preserves the same transaction and index.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core
open VerifyWitness (away)
open VerifySequencePool (permissions)
open Verify
open BtcLean.Script (Flags)
open Core.Legacy (image)

set_option maxRecDepth 65536

variable {tx : Tx} {i : Nat} {input : TxIn} {coin : Coin} {hash : List UInt8}
  {signature : Script.Token}

open SequencePool (headers)

variable {s t out w : State} {sig right : List UInt8} {flags : Flags}
  {a : Word} {n : Nat} {empty : Bool}

/-- A low caller read outside both stack frames and the heap has
exactly the same value after the digest replaces the duplicate. -/
theorem ZeroKeyPublished.external (run : ZeroKeyPublished flags hash right s t out w)
    (done : NullDigestReturn flags right [] (firstPtr right) 0 (headers 4) 0 t out)
    (fit : a.toNat + n ≤ 0x4000000) (low : a.toNat + n ≤ 0x7000 ∨ 0x8000 ≤ a.toNat) :
    readLE w.mem a n = readLE t.mem a n := by
  obtain ⟨_, placed, _, _, mem, _⟩ := run.path
  have awayFrom {q : Word} {k : Nat}
      (span : q.toNat + k ≤ 2 ^ 64 ∧
        (0x7000 ≤ q.toNat ∧ q.toNat + k ≤ 0x8000 ∨ 0x4000000 ≤ q.toNat)) :
      DisjointRead q k a n := away (by omega)
  rw [mem, placed.read (VerifySequenceFixture.keptRegion fit)
    (awayFrom (by decide)) (awayFrom (by decide))]
  exact done.frame _ _ (awayFrom (by decide)) (awayFrom (by decide))

/-- The returned caller still contains the prior transaction and
checker object, including every byte of the input index. -/
theorem ZeroKeyPublished.transaction
    (run : ZeroKeyPublished flags hash right s t out w)
    (done : NullDigestReturn flags right [] (firstPtr right) 0 (headers 4) 0 t out) :
    Tokenizer.Keeps Core.Legacy.region t.mem w.mem := by
  intro a inside
  unfold Core.Legacy.region at inside
  have same := run.external (a := a) (n := 1) done (by omega) (by omega)
  rw [readByte, readByte] at same
  simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) same

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The witness cursor test still reads the selected input's original
emptiness bit after Core replaces the duplicate key with its digest. -/
theorem ZeroKeyPublished.witness
    (run : ZeroKeyPublished flags hash signature.data s t out w)
    (h : ZeroKeyHashEntry flags sig hash signature s t)
    (done : NullDigestReturn flags signature.data [] (firstPtr signature.data) 0
      (headers 4) 0 t out)
    (view : WitnessView permissions t.mem (s.regs 18) empty) :
    WitnessView permissions w.mem (s.regs 18) empty := by
  have ptr : s.regs 18 = 0x4900 := h.lock.witness
  rw [ptr] at view ⊢
  refine ⟨view.1, view.2.1, ?_⟩
  rw [run.external (a := 0x4900) (n := 8) done (by decide) (by decide),
    run.external (a := 0x4900 + 8) (n := 8) done (by decide) (by decide)]
  exact view.2.2

/-- The selected input still determines the witness comparison,
transaction body and input index after any preserved locking path. -/
theorem ZeroKeyPublished.selected {heap : Memory}
    (run : ZeroKeyPublished flags hash signature.data s t out w)
    (h : ZeroKeyHashEntry flags sig hash signature s t)
    (done : NullDigestReturn flags signature.data [] (firstPtr signature.data) 0
      (headers 4) 0 t out)
    (frame : LockKept w.mem heap)
    (limits : Spend.TxLimits tx.body) (selected : tx.body.inputs.val[i]? = some input)
    (view : WitnessView permissions t.mem (s.regs 18) (tx.inputWitness i).isEmpty)
    (prior : Tokenizer.Keeps Core.Legacy.region (image tx.body i coin) t.mem) :
    WitnessView permissions heap (s.regs 18) (tx.inputWitness i).isEmpty ∧
    Core.Legacy.Readback.body heap (readLE heap (registers flags 14 + 8) 8) = tx.body ∧
    (readLE heap (registers flags 14 + 20) 4).toNat = i := by
  have held : Tokenizer.Keeps Core.Legacy.region (image tx.body i coin) heap :=
    fun a ha => (frame.transaction a ha).trans
      ((run.transaction done a ha).trans (prior a ha))
  obtain ⟨args, fields⟩ := Core.Legacy.fields limits selected held
  obtain ⟨read, index⟩ := Core.Legacy.Readback.readChecker (tx := tx) args fields limits
    (List.getElem?_eq_some_iff.mp selected).choose
  exact ⟨frame.witness h.lock.witness (run.witness h done view), read, index⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
