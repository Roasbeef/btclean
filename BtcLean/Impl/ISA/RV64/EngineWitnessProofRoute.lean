import BtcLean.Impl.ISA.RV64.EngineWitnessProofDispatch

/-!
  # The RV64 checkSignature continuation

  Checked claims:
  * The nil-cache entry reloads the same stack-local record and calls verifySigCheck.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {m heap scratch : Memory} {t c a b u v : State}
  {body : TxBody} {i : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}

open BtcLean.Script.Sighash

variable {y z j s w x : State} {h sig : List UInt8} {input : TxIn}
  {signature key : Script.Token} {tx : Tx}

variable {d e f g k : State}

/-- A mapped method on the ordinary RV64 CHECKSIG path. -/
abbrev ProofCode (m : Memory) (addr : Word) (bytes : Array (BitVec 8)) : Prop :=
  Loaded live old m addr bytes (TextAccess permissions addr bytes.size)

/-- The cache dispatch reserves one 24-byte frame. -/
def proofSP : Word := removalSP - 24

/-- The method dispatch reserves 80 more bytes below the cache selector. -/
def cryptoSP : Word := proofSP - 80

/-- The object, stack and new link all belong to the reached nil branch. -/
structure ProofRoute (e f : State) : Prop where
  /-- The transfer executes the actual linked code. -/
  trace : CheckedTrace permissions e f
  /-- The target is the direct verifier. -/
  pc : f.pc = btcdRV64VerifySigCheckBase
  /-- The link skips the cached-verifier block. -/
  link : f.regs 1 = btcdRV64CheckSignatureBase + 54
  /-- The active frame and thread travel together. -/
  caller : f.regs 2 = proofSP ∧ f.regs 27 = 0x6000
  /-- The original record is passed by address. -/
  arg : f.regs 10 = proofRecord
  /-- Both link saves change only one word. -/
  mem : f.mem = storeLE 8 e.mem proofSP (btcdRV64BaseSigVerifierVerifyBase + 210)

/-- The dispatcher calls verifySigCheck with the same record under the real guard. -/
theorem ProofDispatch.route (h : ProofDispatch c e)
    (code : ProofCode e.mem btcdRV64CheckSignatureBase btcdRV64CheckSignature)
    (guard : readLE e.mem (0x6000 + 16) 8 = 0x7000) :
    ∃ f, ProofRoute e f := by
  obtain ⟨f, path, pc, link, top, g, ptr, mem⟩ :=
    proofRoute (r := e.regs) (sp := proofSP) code.1 code.2.1
      (by rw [h.caller.2]; exact ⟨by decide, readable (by decide)⟩)
      (by rw [h.caller.2, guard, h.caller.1]; decide)
      (h.caller.1.trans (by decide)) ⟨by decide, writable (by decide) (by decide)⟩
      (separate (by decide) (by decide +kernel) (by decide +kernel)) h.args.1
  rw [← h.pc] at path
  rw [h.link, BitVec.add_zero] at mem
  exact ⟨f, path, pc, link, ⟨top, g.trans h.caller.2⟩, ptr.trans h.args.2, mem⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
