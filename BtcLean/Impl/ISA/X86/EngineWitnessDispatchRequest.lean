import BtcLean.Impl.ISA.X86.EngineWitnessDispatchRead

/-!
  # A scoped verification request

  Checked claims:
  * The measured primitive entry has the linked code, actual
    guard, readable inputs, live link and writable argument slots.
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


/-- This exact ABI is in scope at the signature primitive. -/
def cryptoReady (f : State) : Prop :=
  f.pc = btcdAMD64ECDSAVerifyBase ∧ f.regs 4 = ecdsaSP ∧ f.regs 14 = 0x6000 ∧
  readLE f.mem (f.regs 4) 8 = btcdAMD64VerifySigCheckBase + 113 ∧
  (readLE f.mem (f.regs 14 + 16) 8).toNat < (f.regs 4 + -96).toNat ∧
  0 < (f.regs 3).toNat ∧ (f.regs 3).toNat ≤ 520 ∧
  (f.regs 3).toNat ≤ (f.regs 1).toNat ∧ (f.regs 6).toNat < 520 ∧
  (f.regs 6).toNat ≤ (f.regs 8).toNat ∧ f.regs 10 = 32 ∧ f.regs 11 = 32

/-- The actual request includes code coverage, word-sized return
access and the writable private area below the return word. -/
structure CryptoRequest (f : State) : Prop where
  /-- The linked site, thread, link, guard and input limits agree. -/
  ready : cryptoReady f
  /-- The loaded primitive begins at the measured address. -/
  code : Loaded live old f.mem btcdAMD64ECDSAVerifyBase btcdAMD64ECDSAVerify
    (UserSpan permissions.executable btcdAMD64ECDSAVerifyBase btcdAMD64ECDSAVerify.size)
  /-- The actual bytes are readable and fit their capacities. -/
  access : CryptoAccess f
  /-- Both inbound stack reads are permitted. -/
  reads : UserSpan permissions.readable (f.regs 4) 8 ∧
    UserSpan permissions.readable (f.regs 14 + 16) 8
  /-- The seven caller spills and lower scratch are writable. -/
  writes : UserSpan permissions.writable (f.regs 4 + 8) 72 ∧
    UserSpan permissions.writable 0x7000 (shaScratch (f.regs 4))

/-- The measured dispatcher and protected selector suffice for any
two pushed elements satisfying the Script bounds. -/
theorem CryptoAt.requestWithin (crypto : CryptoAt d e f) (frame : Framed d.mem f.mem ecdsaSP 120)
    (reached : DispatchAt j y d) (access : CryptoAccess f)
    (keySize : 0 < (f.regs 3).toNat ∧ (f.regs 3).toNat ≤ 520)
    (derSize : (f.regs 6).toNat < 520) : CryptoRequest f := by
  have kept : Core.Heap.Preserved live old 296 d.mem f.mem :=
    fun _ _ held gap => frame _ _ (outside (by decide) (by decide) held gap)
  obtain ⟨sp, _, thread, _⟩ := crypto.caller
  obtain ⟨k, s, h, cap, _⟩ := id access
  refine ⟨⟨crypto.pc, sp, thread, ?_, ?_, by omega, by omega, k, by omega, s, h, cap⟩,
    reached.images.primitive.after kept, access, ?_, ?_⟩
  · rw [sp, crypto.mem, readLE_store64]
  · rw [thread, sp, frame _ _ (separate (by decide) (by decide) (by decide)),
      reached.images.original.guard]
    decide
  · rw [sp, thread]
    exact ⟨readable (by decide), readable (by decide)⟩
  rw [sp]
  exact ⟨writable (by decide) (by decide), writable (by decide) (by decide)⟩

/-- The original handler and bounded immutable inputs meet every
premise of the ECDSA request. -/
theorem CryptoAt.request (crypto : CryptoAt d e f) (route : SelectorAt d e)
    (reached : DispatchAt j y d) (access : CryptoAccess f)
    (keySize : (f.regs 3).toNat = 65) (derSize : (f.regs 6).toNat = 70) :
    CryptoRequest f :=
  crypto.requestWithin (crypto.frame route) reached access (by omega) (by omega)

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
