import BtcLean.Impl.ISA.CoreTaprootImages
import BtcLean.Impl.ISA.RV64.CoreCallSite
import BtcLean.Impl.ISA.RV64.CoreTapSeed
import BtcLean.Impl.ISA.RV64.HasherKept
import BtcLean.Impl.ISA.RV64.HasherPoint
import BtcLean.Impl.ISA.RV64.WitnessHashPair

/-!
  # The verifiers of Core's base class on RV64

  The caching verifiers call the functions of
  GenericTransactionSignatureChecker by their addresses. Each one checks the
  stack guard, releases its frame and jumps to the method of the key. The
  method then returns to the caller of the base class.

  Checked claims:
  * The method starts with the caller's stack pointer and return address, and
    with the key, the hash and the signature in its argument registers.
  * Only the released frame changes.
-/

namespace BtcLean.Impl.ISA.RV64.CacheBase

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open scoped CoreTap
open CoreTap (skip)
open scoped Eval.WitnessHash
open Hasher
open StackBlock (spots spotStore)
open CoreSha (saved)

set_option maxRecDepth 65536

/-- VerifyECDSASignature with its frame of 32 bytes. -/
abbrev ecdsa : Routine where
  base := coreRV64VerifyECDSASignatureBase
  code := coreRV64VerifyECDSASignature
  size := 4128

/-- VerifySchnorrSignature with its frame of 48 bytes. -/
abbrev schnorr : Routine where
  base := coreRV64VerifySchnorrSignatureBase
  code := coreRV64VerifySchnorrSignature
  size := 4144

variable {p : Permissions} {sp cell : Word} {m : Memory} {r : Nat → Word}

/-- The state in which the method of the key starts. -/
structure Passed (sp : Word) (r : Nat → Word) (m : Memory) (size : Nat) (pc : Word) (u : State) :
    Prop where
  /-- Control is at the method. -/
  pc : u.pc = pc
  /-- The frame is released. -/
  top : u.regs 2 = sp + BitVec.ofNat 64 size
  /-- The return address is the caller's. -/
  link : u.regs 1 = r 1
  /-- The callee-saved registers have their values. -/
  kept : ∀ j ∈ saved, u.regs j = r j
  /-- Only the frame changes. -/
  mem : Changes (spots sp [(0#64, size)]) m u.mem

/-- VerifyECDSASignature starts CPubKey::Verify. -/
theorem ecdsaPassed (env : Env ecdsa p sp m) (top : r 2 = sp + 32#64)
    (got : Foreign ecdsa p sp 0xd04a98 8) (link : readLE m 0xd04a98 8 = cell)
    (guarded : Foreign ecdsa p sp cell 8) (round : cell.toNat % 8 = 0) :
    CheckedArrives p ⟨coreRV64VerifyECDSASignatureBase, r, m⟩ (fun u =>
      Passed sp r m 32 coreRV64PubKeyVerifyBase u ∧
      u.regs 10 = r 12 ∧ u.regs 11 = r 13 ∧ u.regs 12 = r 11) := by
  have code : Mapped coreRV64VerifyECDSASignatureBase coreRV64VerifyECDSASignature m := env.text.1
  have ex := env.text.2
  replace got : Foreign ecdsa p sp (coreRV64VerifyECDSASignatureBase + 7036260#64) 8 := got
  replace link : readLE m (coreRV64VerifyECDSASignatureBase + 7036260#64) 8 = cell := link
  rv_window code ex
  simp only [BitVec.reduceNeg, BitVec.reduceAdd, link, top, BitVec.add_assoc]
  refine ⟨⟨by decide, got.1⟩, ⟨round, guarded.1⟩, ?_⟩
  iterate 2 rv_tap_put env code ex coreRV64VerifyECDSASignatureBase coreRV64VerifyECDSASignature
    with [top, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  have outer (h : Memory) (one two : Word) :
      readLE (storeLE 8 (storeLE 8 h (sp + 8#64) one) (sp + 24#64) two) cell 8 =
        readLE h cell 8 := by
    simp (disch := decide) only [skip guarded]
  have slot8 (h : Memory) (one two : Word) :
      readLE (storeLE 8 (storeLE 8 h (sp + 8#64) one) (sp + 24#64) two) (sp + 8#64) 8 = one := by
    simp (disch := decide) only [DisjointRead.read_field, Scan.read_eight]
  have slot24 (h : Memory) (one two : Word) :
      readLE (storeLE 8 (storeLE 8 h (sp + 8#64) one) (sp + 24#64) two) (sp + 24#64) 8 = two := by
    simp only [Scan.read_eight]
  simp (config := { decide := true }) only [outer, slot8, BitVec.xor_self, ↓reduceIte]
  refine ⟨env.get (by decide), ⟨round, guarded.1⟩, ?_⟩
  rv_window code ex
  simp only [BitVec.reduceNeg, BitVec.reduceAdd, BitVec.add_assoc, slot24]
  refine ⟨env.get (by decide), _, .refl, ⟨rfl, rfl, rfl, by simp [saved, put], ?_⟩, rfl, rfl,
    rfl⟩
  exact (spotStore (r := (0#64, 32)) (by simp) (by decide) _ _).trans
    (spotStore (r := (0#64, 32)) (by simp) (by decide) _ _)

/-- VerifySchnorrSignature starts XOnlyPubKey::VerifySchnorr. -/
theorem schnorrPassed (env : Env schnorr p sp m) (top : r 2 = sp + 48#64)
    (got : Foreign schnorr p sp 0xd04a98 8) (link : readLE m 0xd04a98 8 = cell)
    (guarded : Foreign schnorr p sp cell 8) (round : cell.toNat % 8 = 0) :
    CheckedArrives p ⟨coreRV64VerifySchnorrSignatureBase, r, m⟩ (fun u =>
      Passed sp r m 48 coreRV64XOnlyVerifySchnorrBase u ∧
      u.regs 10 = r 13 ∧ u.regs 11 = r 14 ∧ u.regs 12 = r 11 ∧ u.regs 13 = r 12) := by
  have code : Mapped coreRV64VerifySchnorrSignatureBase coreRV64VerifySchnorrSignature m :=
    env.text.1
  have ex := env.text.2
  replace got : Foreign schnorr p sp (coreRV64VerifySchnorrSignatureBase + 7036160#64) 8 := got
  replace link : readLE m (coreRV64VerifySchnorrSignatureBase + 7036160#64) 8 = cell := link
  rv_window code ex
  simp only [BitVec.reduceNeg, BitVec.reduceAdd, link, top, BitVec.add_assoc]
  refine ⟨⟨by decide, got.1⟩, ⟨round, guarded.1⟩, ?_⟩
  iterate 3 rv_tap_put env code ex coreRV64VerifySchnorrSignatureBase
    coreRV64VerifySchnorrSignature with
    [top, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  have outer (h : Memory) (one two three : Word) :
      readLE (storeLE 8 (storeLE 8 (storeLE 8 h (sp + 24#64) one) (sp + 8#64) two) (sp + 40#64)
        three) cell 8 = readLE h cell 8 := by
    simp (disch := decide) only [skip guarded]
  have slot24 (h : Memory) (one two three : Word) :
      readLE (storeLE 8 (storeLE 8 (storeLE 8 h (sp + 24#64) one) (sp + 8#64) two) (sp + 40#64)
        three) (sp + 24#64) 8 = one := by
    simp (disch := decide) only [DisjointRead.read_field, Scan.read_eight]
  have slot8 (h : Memory) (one two three : Word) :
      readLE (storeLE 8 (storeLE 8 (storeLE 8 h (sp + 24#64) one) (sp + 8#64) two) (sp + 40#64)
        three) (sp + 8#64) 8 = two := by
    simp (disch := decide) only [DisjointRead.read_field, Scan.read_eight]
  have slot40 (h : Memory) (one two three : Word) :
      readLE (storeLE 8 (storeLE 8 (storeLE 8 h (sp + 24#64) one) (sp + 8#64) two) (sp + 40#64)
        three) (sp + 40#64) 8 = three := by
    simp only [Scan.read_eight]
  simp (config := { decide := true }) only [outer, slot24, BitVec.xor_self, ↓reduceIte]
  refine ⟨env.get (by decide), ⟨round, guarded.1⟩, ?_⟩
  rv_window code ex
  simp only [BitVec.reduceNeg, BitVec.reduceAdd, BitVec.add_assoc, slot8, slot40]
  refine ⟨env.get (by decide), env.get (by decide), _, .refl,
    ⟨rfl, rfl, rfl, by simp [saved, put], ?_⟩, rfl, rfl, rfl, rfl⟩
  exact ((spotStore (r := (0#64, 48)) (by simp) (by decide) _ _).trans
    (spotStore (r := (0#64, 48)) (by simp) (by decide) _ _)).trans
    (spotStore (r := (0#64, 48)) (by simp) (by decide) _ _)

end BtcLean.Impl.ISA.RV64.CacheBase
