import BtcLean.Impl.ISA.RV64.VerifyBackupResultFrame
import BtcLean.Impl.ISA.RV64.VerifyKeyHashTrueDepth
import BtcLean.Impl.ISA.RV64.VerifyKeyHashFalseDepth

/-!
  # The RV64 caller after CHECKSIG publishes its decision

  The two branches differ in storage for the Boolean. The first
  slot, its temporary pointer, the stack end and the new byte bound
  all writes to the caller.

  Checked claims:
  * Publishing either decision preserves the selected witness cursors.
  * Both enclosing frames, the optional saved pair and the canary survive.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Scan (Framed)
open VerifyWitness (sp away)
open VerifySequencePool (permissions)
open Verify
open BtcLean.Script (Flags)
open KeyHash (HandlerHistory Compared PairRemoved AfterPair Decided AtCompare)

set_option maxRecDepth 65536

variable {m heap : Memory} {s t u v w z out call reply result : State}
  {sig hash left right : List UInt8} {flags : Flags} {signature key : Script.Token}
  {array ptr address fresh : Word} {method : UInt8} {a b q first site : State}

open BtcLean.Impl.ISA.EvalImages
open Core.SequencePool (signatureBuffer)
variable {x y p final : State} {ok empty : Bool}

open Core.SequencePool (headers payload reader)
open KeyHash (StackRoom trueStack falseStack AtResult ImageAt OperandsReleased TrueDepth)
open BtcLean.Impl.ISA.SpendImages
open VerifySequenceFixture (readable)

/-- The interpreter stores a one-byte true vector or an empty false vector. -/
def resultStack [room : StackRoom (BitVec 64)] (ok : Bool) (m : Memory) : Memory :=
  if ok then trueStack m else falseStack m

/-- Both decision branches preserve reads outside the result header, scratch,
stack end and the payload allocated only by the true branch. -/
theorem resultStack_read [room : StackRoom (BitVec 64)] {a : Word} {k : Nat} (ok : Bool)
    (m : Memory)
    (slot : DisjointRead (headers room.slots) 24 a k)
    (scratch : DisjointRead (child sp + 120) 8 a k)
    (endAt : DisjointRead (sp + 64) 8 a k) (byte : DisjointRead (payload 2) 1 a k) :
    readLE (resultStack ok m) a k = readLE m a k := by
  cases ok
  · exact KeyHash.falseStack_read m slot scratch endAt
  exact KeyHash.trueStack_read m slot scratch endAt byte

/-- A complete caller region disjoint from the four result writes survives
both branches of CHECKSIG publication. -/
theorem resultStack_region [room : StackRoom (BitVec 64)] {a : Word} {k : Nat} (ok : Bool)
    (m : Memory)
    (slot : DisjointRead (headers room.slots) 24 a k)
    (scratch : DisjointRead (child sp + 120) 8 a k)
    (endAt : DisjointRead (sp + 64) 8 a k) (byte : DisjointRead (payload 2) 1 a k) :
    KeepsRegion m (resultStack ok m) a k :=
  fun i n hi => resultStack_read _ _ (slot.field i n hi) (scratch.field i n hi)
    (endAt.field i n hi) (byte.field i n hi)

/-- The selected witness cursors survive release of the operands and the
replacement of the first stack item by the decision. -/
theorem resultStack_view [room : StackRoom (BitVec 64)] (ok : Bool)
    (h : WitnessView permissions m 0x4900 empty) :
    WitnessView permissions (resultStack ok m) 0x4900 empty := by
  have both := resultStack_region (a := 0x4900) (k := 16) ok m
    (KeyHash.baseAway (by decide)) (away (by decide)) (away (by decide)) (away (by decide))
  refine ⟨h.1, h.2.1, ?_⟩
  have start : readLE (resultStack ok m) 0x4900 8 = readLE m 0x4900 8 :=
    both 0 8 (by decide)
  erw [start, both 8 8 (by decide)]
  exact h.2.2

/-- The registers saved by both callers, the P2SH bit, the optional
backup and the guard survive publication of either result. -/
theorem ReturnState.publish (caller : ReturnState flags left right s m)
    (sa : left.length ≤ 520) (kb : right.length ≤ 520) (ok : Bool) :
    ReturnState flags left right s (resultStack ok m) := by
  have keep : KeyHash.PreservesCaller m (resultStack ok m) := by
    cases ok
    · exact KeyHash.falseStack_caller _
    exact KeyHash.trueStack_caller _
  apply caller.after sa kb
  · intro off lo hi
    apply keep <;> rw [BitVec.toNat_add, show (child sp).toNat = 0x7660 by decide] <;> omega
  · intro off lo hi
    apply keep <;> rw [BitVec.toNat_add, show sp.toNat = 0x7d30 by decide] <;> omega
  · exact keep _ (by decide) (by decide) (by decide)
  · exact resultStack_region _ _ (away (by decide)) (away (by decide)) (away (by decide))
      (away (by decide))
  · exact resultStack_region _ _ (away (by decide)) (away (by decide)) (away (by decide))
      (away (by decide))
  all_goals exact keep _ (by decide) (by decide) (by decide)

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
