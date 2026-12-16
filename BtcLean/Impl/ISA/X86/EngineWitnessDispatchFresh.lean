import BtcLean.Impl.ISA.X86.EngineWitnessDispatchTruth

/-!
  # The x86-64 CHECKSIG true-item allocation

  Checked claims:
  * Every independent private stack choice returns a fresh, zeroed byte.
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


/-- The byte is after the HASH160 object and before the conversion window. -/
def acceptedPtr : Word := window 4 + 128

/-- All previous windows and the 20-byte hash remain occupied.
Later windows, including the exceptional digest, are also protected. -/
def acceptedOccupied (x : Word) : Prop :=
  x.toNat < (window 4).toNat + 20 ∨ (window 5).toNat ≤ x.toNat

/-- Only the allocator's private stack may change below the result. -/
def acceptedLive (x : Word) : Prop :=
  acceptedOccupied x ∧ shaScratch issueSP ≤ (x - 0x7000).toNat

/-- The one-byte allocation is accessible and avoids all occupied objects. -/
theorem acceptedSpace :
    Allocated permissions acceptedOccupied issueSP acceptedPtr 1 := by
  refine ⟨⟨by decide, readable (by decide), interval (by decide) ?_⟩,
    interval (by decide) (fun _ lo hi => ⟨hi.trans_le (by decide),
      .inr ⟨le_trans (by decide) lo, lt_of_lt_of_le hi (by decide)⟩⟩), by decide,
    separate (by decide) (by decide) (by decide)⟩
  intro x lo hi alive
  rcases alive with before | after
  · exact (Nat.not_lt_of_ge (le_trans (by decide) lo)) before
  exact (Nat.not_lt_of_ge (le_trans (by decide) after)) hi

/-- A successful no-growth newobject response for the actual array
type, size and link. The service may use the private stack below SP. -/
def acceptedReply (scratch : Memory) (k : State) : Option State :=
  let n := readLE k.mem (k.regs 0) 8
  if k.pc = btcdAMD64NewObjectBase ∧ k.regs 4 = issueSP ∧
      readLE k.mem issueSP 8 = btcdAMD64OpcodeCheckSigBase + 2493 ∧
      k.regs 14 = 0x6000 ∧ (readLE k.mem (k.regs 14 + 16) 8).toNat < issueSP.toNat ∧
      k.regs 0 = btcdAMD64TrueTypeBase ∧ n = 1 ∧ readLE k.mem (k.regs 0 + 8) 8 = 0 then
    some (resume k acceptedPtr (LegacyBuffer.clear (clobber k.mem scratch issueSP) acceptedPtr n))
  else none

/-- A successful allocator reply returns the array and restores the caller. -/
structure TrueGrant (scratch : Memory) (k g : State) : Prop where
  /-- The guarded service takes the reached input. -/
  reply : acceptedReply scratch k = some g
  /-- The caller's link is used and its live storage survives. -/
  caller : Next.Resumes acceptedLive k g
  /-- The nested link determines the continuation. -/
  pc : g.pc = btcdAMD64OpcodeCheckSigBase + 2493
  /-- AX returns the actual allocation. -/
  ptr : g.regs 0 = acceptedPtr
  /-- The array avoids earlier allocations, including later windows. -/
  fresh : Allocated permissions acceptedOccupied issueSP acceptedPtr 1
  /-- The sole byte starts at zero. -/
  zero : g.mem acceptedPtr = 0
  /-- The private stack is writable. -/
  stack : UserSpan permissions.writable 0x7000 (shaScratch issueSP)

/-- Every choice of allocator scratch yields a zeroed result
and returns to the actual +2493 continuation. -/
theorem TrueRequest.grant (req : TrueRequest signature t k) (scratch : Memory) :
    ∃ g, TrueGrant scratch k g := by
  have link : readLE k.mem issueSP 8 = btcdAMD64OpcodeCheckSigBase + 2493 := by
    rw [req.mem, readLE_store64]
  obtain ⟨sp, _, thread, _⟩ := req.caller
  have info := req.info
  refine ⟨resume k acceptedPtr (LegacyBuffer.clear (clobber k.mem scratch issueSP) acceptedPtr 1),
    ?_, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩,
    (show readLE k.mem (k.regs 4) 8 = _ by rw [sp, link]), rfl, acceptedSpace,
    rfl, writable (by decide) (by decide)⟩
  · unfold acceptedReply
    dsimp only
    rw [req.typ, info.size]
    exact ite_eq_left ⟨req.pc, sp, link, thread, by rw [thread, req.guard]; decide,
      rfl, rfl, info.ptrs⟩
  intro addr alive
  have away : ¬ (addr - acceptedPtr).toNat < (1 : Word).toNat := by
    intro hit
    have here := acceptedSpace.1.2.2.2 (addr - acceptedPtr).toNat hit
    rw [BitVec.ofNat_toNat, BitVec.add_comm] at here
    change ¬acceptedOccupied (addr - acceptedPtr + acceptedPtr) at here
    rw [BitVec.sub_add_cancel] at here
    exact here alive.1
  simp only [resume, LegacyBuffer.clear, LegacyBuffer.replace, ite_eq_right away,
    clobber, ite_eq_right (Nat.not_lt.mpr alive.2)]

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
