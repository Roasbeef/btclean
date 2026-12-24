import BtcLean.Impl.ISA.RV64.VerifyKeyHashCheckerMove

/-!
  # Both RV64 signature copy branches

  The callee sees the entire signature first. The last byte is removed
  only after the two transfer paths have joined.

  Checked claims:
  * The hardware byte copy and the resolved move return at the same PC,
    with identical bounds, register guarantees and byte semantics.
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
  {ptr address array : Word} {script signature key : List UInt8}
  {s t u v w x y z b : State}

open VerifyWitness (sp)
open VerifySequenceFixture (kept live)
open Core.SequencePool (reader)
open Eval.Payload.Sequence (Store)
open BtcLean.Script (findAndDelete payToPubKeyHashScript pushEncoding)
open Verify (child)

open Core.SequencePool (headers)
open VerifySequenceFixture (readable regs releases)
open VerifySequencePool (respond)
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.SpendImages
open Tokenizer (Keeps)

variable {out : State}

open VerifyWitness (allocate)
open Core.SequencePool (signatureBuffer)
variable {keep : Word → Prop}

/-- The checker makes no library call for one byte and uses the
linked move stub exactly once for all longer signatures. -/
def SignatureTransfer (keep : Word → Prop) (ptr : Word) (n : Nat) (s t : State) : Prop :=
  (n = 1 ∧ CheckedTrace permissions s t) ∨
    (1 < n ∧ ∃ u, CheckedTrace permissions s u ∧ u.pc = coreRV64MemmovePLTBase ∧
      Memmove.Via permissions keep respond 0x5300 (coreRV64CheckECDSASignatureBase + 260)
        deleteFrame ptr signatureBuffer n u t)

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- Both nonempty copy paths reach the same header update, with the
new signature matching each original byte and every other byte preserved. -/
theorem copySignature (image : ScriptImage script s.mem) (size : script.length ≤ 10000)
    (pc : s.pc = coreRV64CheckECDSASignatureBase + (if n = 1 then 460 else 252))
    (dest : s.regs 10 = signatureBuffer) (src : s.regs 11 = ptr) (len : s.regs 12 = word n)
    (one : s.regs 15 = 1) (held : SignatureLive r s.regs n)
    (pos : 0 < n) (bound : n ≤ 520) (read : Span permissions.readable ptr n)
    (source : Span keep ptr n)
    (fresh : Core.Heap.Fresh keep permissions.readable permissions.writable 0 0 signatureBuffer n) :
    ∃ t, SignatureTransfer keep ptr n s t ∧ t.pc = coreRV64CheckECDSASignatureBase + 260 ∧
      SignatureLive r t.regs n ∧ Core.Copy.Prefix s.mem t.mem ptr signatureBuffer n n := by
  have code := image.mapped size (imageIndex coreRV64CheckECDSASignatureBase)
    (code := coreRV64CheckECDSASignature) rfl (by decide +kernel)
  have ex := executable .checkECDSA (by decide +kernel)
  by_cases single : n = 1
  · subst n
    rw [ite_eq_left rfl] at pc
    obtain ⟨t, run, stop, regs, copied⟩ :=
      checkerSingleByte code ex held dest src len one read (fresh.apart source)
    rw [← pc] at run
    exact ⟨t, .inl ⟨rfl, run⟩, stop, regs, copied⟩
  rw [ite_eq_right single] at pc
  obtain ⟨u, run, site, link, dst, start, count, liveAt, same⟩ :=
    checkerMoveCall code ex held dest src len
  rw [← pc] at run
  obtain ⟨t, call, stop, regs, copied⟩ := signatureMove ((image.trace run).move size)
    site link liveAt dst start count (by omega) bound read source fresh
  rw [same] at copied
  exact ⟨t, .inr ⟨by omega, u, run, site, call⟩, stop, regs, copied⟩

omit supplied in
/-- The signature allocation separates its destination from all live
objects while making each byte both readable and writable. -/
theorem SignatureAllocation.fresh (h : SignatureAllocation keep n s t) :
    Core.Heap.Fresh keep permissions.readable permissions.writable 0 0 signatureBuffer n :=
  h.2.2.2.2.2.2.2.2.2.2.2

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
