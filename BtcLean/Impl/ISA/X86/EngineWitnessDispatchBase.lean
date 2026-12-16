import BtcLean.Impl.ISA.X86.ExecuteDispatchTls
import BtcLean.Impl.ISA.X86.EngineWitnessDispatchBack

/-!
  # The verifier preserves thread-local state

  Checked claims:
  * The checked search, its moves and both linked returns preserve FS.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead storeLE readLE_store64)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (old live window separate outside interval)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {body : TxBody} {i n : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}
  {m heap scratch first second third fourth : Memory}
  {s t u v a b c d e f g j k x y z : State} {p : Permissions}

variable {tx : Tx} {hash sig : List UInt8} {w : State}
  {input : TxIn} {signature key : Script.Token}

open BtcLean.Impl.ISA.RV64.EngineWitness (low)
variable {o j l z result out dest : State} {link : Word} {bytes : List UInt8}


variable {q r z1 z2 : State}

/-- Neither a checked step nor a scoped move changes the TLS base. -/
theorem FindTrace.fsBase (trace : FindTrace s t) : t.fsBase = s.fsBase := by
  induction trace with
  | refl => rfl
  | tail _ step ih =>
    rcases step with step | move
    · exact (CheckedTrace.fsBase (.single step)).trans ih
    rw [move.reply]
    exact ih

/-- Both epilogues after the deletion loop preserve the caller's TLS. -/
theorem Removed.fsBase (path : Removed hash bytes s t) : t.fsBase = s.fsBase := by
  obtain ⟨_, first, second⟩ := path.trace
  obtain ⟨_, run, finish⟩ := first.trace
  exact second.fsBase.trans (finish.fsBase.trans run.fsBase)

/-- The two additional allocator returns, deletion calls and signing
call deliver the original FS base to the cache test. The memory outside
the active scratch and above the original stack limit is retained. -/
theorem DispatchAt.before (reached : DispatchAt j y d)
    (found : PatternFind j hash bytes z1 z2)
    (ask : FindRequest z2 a)
    (answer : BufferGrant findSP deletedPtr (btcdAMD64FindAndDeleteBase + 101) first a b)
    (path : CheckedTrace permissions b s) (removal : RemovalResult hash bytes j s t)
    (entry : LegacyHashAt m body i hash bytes method j t u)
    (cut : SigningCut u v 75) (req : SingleRequest v q) (grant : SingleGrant second q g)
    (returned : SingleReturned g y) :
    d.fsBase = j.fsBase ∧ Core.Heap.Preserved live old 296 j.mem d.mem := by
  refine ⟨?_, Core.Heap.Preserved.trans ?_ reached.call.kept⟩
  · rw [reached.call.caller.2.2.2.1, returned.caller.2.2.2.1, grant.caller.2.2.2.2.1,
      req.caller.2.2.2.1, cut.caller.2.2.2.1, entry.call.trace.fsBase,
      removal.removed.fsBase, path.fsBase, answer.caller.2.2.2.2.1,
      ask.caller.2.2.2.1, found.caller.2.2.2.1]
  apply ((removal.kept.trans entry.call.kept).trans (grant.kept req cut)).trans
  apply bufferExternal (sp := signingSP) (ptr := singlePtr) (by decide) (by decide) (by decide)
  intro addr hold
  have no : ¬(addr - singlePtr).toNat < 1 := by
    have lt := hold.1
    rw [BitVec.toNat_sub]
    omega
  rw [returned.mem, storeLE, ite_eq_right no]

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
