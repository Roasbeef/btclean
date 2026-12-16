import BtcLean.Impl.ISA.RV64.VerifyKeyHashDeleteReadEntry

/-!
  # All access permissions for the nested token reader

  The mapped routine uses a different base from the caller but the same
  relocated guard. All permissions come from the original fixture.

  Checked claims:
  * The actual call supplies code access, readable guard and script bytes,
  *     aligned frame accesses and two writable output references.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access imageIndex executable)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {n width : Nat}
  {ptr address array : Word} {hash signature key : List UInt8}
  {s t u v w x y z b : State}

open Core.SequencePool (signatureBuffer)

variable {data : Word} {back out : State} {idx len removed : Nat}
  {kept : List UInt8}

open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Script (payToPubKeyHashScript)
open VerifySequenceFixture (readable writable)

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The nested reader uses the same resolved guard as its caller. -/
theorem DeleteInputs.guardAddress (h : DeleteInputs hash signature data m)
    (size : hash.length = 20) : GetOp.guardAddress coreRV64GetOpBase m = 0x6028 :=
  h.image.field (base := 0xd04a98) size rfl (by decide)

/-- Every reader access lies in a permitted span. The script length is
the exact suffix length, so the end case requires no script byte load. -/
theorem DeleteInputs.readerAccess (h : DeleteInputs hash signature data m)
    (call : ReaderCall q) (size : hash.length = 20) (bound : idx ≤ 25) :
    GetOp.ReaderAccess permissions coreRV64GetOpBase q m (lockAt idx)
      (lockTail hash idx).length := by
  have loc := lockAt_toNat bound
  have width : (lockTail hash idx).length = 25 - idx := lockTail_length size
  have area := call.area
  have ip := call.2.2.1
  have op := call.2.2.2.2.1
  exact ⟨executable .reader (by decide +kernel), access (by decide),
    by rw [h.guardAddress size]; exact access (by decide),
    by rw [area]; exact readable (by decide),
    by rw [area]; exact writable (by decide) (by decide),
    by rw [area]; decide, readable (by omega),
    by rw [ip]; exact access (by decide),
    by rw [ip]; exact writableAt (by decide),
    by rw [op]; exact writableAt (by decide)⟩

/-- The nested frame and outputs leave the guard and its linkage
cell available until the reader returns. -/
theorem DeleteInputs.readerGuard (h : DeleteInputs hash signature data m)
    (call : ReaderCall q) (size : hash.length = 20) :
    DisjointRead (GetOp.area q).sp 112 (coreRV64GetOpBase + 0x6b153e) 8 ∧
    (GetOp.area q).Clear 112 (GetOp.guardAddress coreRV64GetOpBase m) 8 := by
  rw [call.area, h.guardAddress size]
  exact ⟨away (by decide), away (by decide), away (by decide), away (by decide)⟩

omit supplied in
/-- The original reader link, stack, both cursors and all loop
registers are recovered at the return from GetScriptOp. -/
theorem Remaining.restored {a : Nat → Word} (h : Remaining r q idx len removed)
    (save : GetOp.Restored q a) : Remaining r a idx len removed := by
  obtain ⟨_, top, gp, tp, f, g, j, k, l, o, p, x, y, _, v, _⟩ := save
  simpa only [Remaining, DeleteRegs, DeleteLive, top, gp, tp, f, g, j, k, l, o, p, x, y, v]
    using h

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
