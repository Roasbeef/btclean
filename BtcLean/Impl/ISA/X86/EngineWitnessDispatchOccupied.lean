import BtcLean.Impl.ISA.X86.EngineWitnessDispatchFresh

/-!
  # Earlier storage survives the Boolean allocation

  Checked claims:
  * The active caller, earlier windows and later objects survive the call and store.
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


open BtcLean.Impl.ISA.RV64.EngineWitness (prior priorSpan)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)

/-- The link and lower allocator scratch may be reused. Every occupied
caller region beyond those bytes retains its exact contents. -/
def AcceptedKept (m heap : Memory) : Prop :=
  ∀ x n, Span acceptedOccupied x n → DisjointRead 0x7000 (shaScratch issueSP + 8) x n →
    readLE heap x n = readLE m x n

/-- The request writes one link. The response retains every occupied
caller read outside that link and bounded allocator scratch. -/
theorem TrueGrant.retained (grant : TrueGrant scratch k g)
    (request : TrueRequest signature t k) : AcceptedKept t.mem g.mem := by
  intro x n held gap
  have live : Span acceptedLive x n := ⟨held.1, fun j hj =>
    ⟨held.2 j hj, le_trans (Nat.le_add_right _ 8) (gap j hj)⟩⟩
  have link : DisjointRead issueSP 8 x n := gap.storeField (shaScratch issueSP) 8 le_rfl
  rw [grant.caller.2.2.2.2.2.2.2.read live, request.mem, link.read_store]

/-- Storing the one in the fresh byte cannot change any occupied read. -/
theorem AcceptedKept.after (kept : AcceptedKept m heap)
    (mem : y.mem = storeLE 1 heap acceptedPtr 1) : AcceptedKept m y.mem := by
  intro x n held gap
  rw [mem, (acceptedSpace.apart held).read_store, kept _ _ held gap]

/-- Reads in the original frame and two engine windows agree above the link. -/
theorem AcceptedKept.read (kept : AcceptedKept m heap)
    (held : Span (prior 2) ptr n) (gap : DisjointRead 0x7000 (shaScratch issueSP + 8) ptr n) :
    readLE heap ptr n = readLE m ptr n :=
  kept _ _ (held.mono fun _ h => .inl (lt_of_lt_of_le h
    (by decide : (window 2).toNat ≤ (window 4).toNat + 20))) gap

/-- The entire caller and engine interval protected by SigLocals survives. -/
theorem AcceptedKept.locals (kept : AcceptedKept m heap) : SigLocals m heap :=
  fun _ _ held gap => kept.read held (gap.storeField 0 _ (by decide))

/-- The original engine, saved frame and stack state survive the
allocation and the store, given the preserved thread registers. -/
theorem SigOrigin.afterTrueWith {bits : Word}
    (orig : SigOrigin a t bits) (kept : AcceptedKept t.mem y.mem)
    (abi : y.fsBase = t.fsBase ∧ y.regs 46 = 0 ∧ y.regs 47 = 0) : SigOrigin a y bits := by
  have same (x : Word) (n : Nat) (hi : x.toNat + n ≤ (window 2).toNat)
      (lo : (0x7000 : Word).toNat + (shaScratch issueSP + 8) ≤ x.toNat) :
      readLE y.mem x n = readLE t.mem x n :=
    kept.read (priorSpan hi)
      (separate (by decide) (hi.trans (Nat.le_of_lt (window 2).isLt)) (.inl lo))
  refine ⟨fun _ _ held gap depth =>
    (kept.locals _ _ held gap).trans (orig.higher _ _ held gap depth),
    ?_, ?_, (same _ _ (by decide) (by decide)).trans orig.saved,
    abi.1.trans orig.abi.1, abi.2⟩
  · simp (disch := decide) only [SliceAt, same]
    exact orig.header
  simp (disch := decide) only [same]
  exact orig.policy

/-- The clear-flag caller survives the allocation and checked store. -/
theorem SigOrigin.afterTrue (orig : SigOrigin a t) (kept : AcceptedKept t.mem y.mem)
    (abi : y.fsBase = t.fsBase ∧ y.regs 46 = 0 ∧ y.regs 47 = 0) : SigOrigin a y :=
  orig.afterTrueWith kept abi

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
