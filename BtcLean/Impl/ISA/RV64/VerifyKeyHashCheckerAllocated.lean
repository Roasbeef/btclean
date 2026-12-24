import BtcLean.Impl.ISA.RV64.VerifyKeyHashCheckerAllocate
import BtcLean.Impl.ISA.RV64.VerifyKeyHashCheckerMemory

/-!
  # A live RV64 signature allocation for a matched key

  The caller's stack history supplies the live set. The key copy and
  the concrete allocation are separate checked calls on this path.

  Checked claims:
  * The checker obtains one fresh byte for each signature byte, including
    the trailing hash mode, with its key and caller memory intact.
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

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The linked checker has returned from operator new with its
signature header cleared and the full signature length available. -/
structure CheckerAllocated (hash signature key : List UInt8) (ptr address array : Word)
    (r : Nat → Word) (s t : State) : Prop where
  /-- Both calls are on one path through the two key tag tests. -/
  path : ∃ u v, CopiedKey hash signature key ptr address array r s u ∧
    CheckedTrace permissions u v ∧
    SignatureAllocation (retained ptr address array signature key) signature.length v t
  /-- The next instruction reloads the beginning of the signature vector. -/
  pc : t.pc = coreRV64CheckECDSASignatureBase + 224
  /-- The new region and the original length are in the expected registers. -/
  args : t.regs 10 = signatureBuffer ∧ t.regs 21 = word signature.length
  /-- The saved arguments still identify the checker, vectors and script. -/
  held : CheckerHeld s.regs t.regs
  /-- The three pointer fields are empty before copying. -/
  clear : readLE t.mem (deleteFrame + 8) 8 = 0 ∧ readLE t.mem (deleteFrame + 16) 8 = 0 ∧
    readLE t.mem (deleteFrame + 24) 8 = 0
  /-- The caller and local key are intact. -/
  memory : CheckerMemory hash signature key ptr address array r s.regs t.mem
  /-- The only writes so far are in the checker frame. -/
  frame : Framed s.mem t.mem deleteFrame 224

/-- The allocation uses the original signature length and preserves both inputs. -/
theorem CheckerReady.allocateSignature {bits : Word}
    (h : CheckerReady hash signature key ptr address array r w bits)
    (size : hash.length = 20) (good : Spend.HasKeyShape key)
    (space : BeforeBuffer ptr address array signature key)
    (pos : 0 < signature.length) (bound : signature.length ≤ 520) :
    ∃ out, CheckerAllocated hash signature key ptr address array r w out := by
  cases key with
  | nil => simp [Spend.HasKeyShape] at good
  | cons tag rest =>
    obtain ⟨u, copied⟩ := h.copyKey size good
    have code := copied.inputs.image.mapped size (imageIndex coreRV64CheckECDSASignatureBase)
      (code := coreRV64CheckECDSASignature) rfl (by decide +kernel)
    obtain ⟨a, tests, pc, held, same⟩ := checkerRetest code h.access copied.held copied.bytes good
    rw [← copied.pc] at tests
    have vector := signatureHeader copied.inputs.store
    have ptrSig : a.regs 9 = array := held.2.2.1.trans h.args.2.2.1
    rw [← same, ← ptrSig] at vector
    obtain ⟨call, path, entry, link, arg, len, liveAt, after⟩ :=
      checkerSignatureCall (tests.mapped code h.access.2) h.access held vector pos bound
    rw [← pc] at path
    rw [same] at after
    have short := keyCopyLength good
    have writes : Framed u.mem call.mem deleteFrame 64 := by
      rw [after]
      exact fun _ _ gap => clearSignature_frame u.mem _ _ (gap.storeField 0 32 (by decide))
    refine ⟨allocate call signatureBuffer,
      ⟨u, call, copied, tests.trans path,
        space.allocateSignature entry link liveAt.1.1 arg pos bound⟩,
      link, ⟨rfl, len⟩, ?_, ?_, copied.memory.low writes size (by omega), ?_⟩
    · exact liveAt
    · change readLE call.mem _ _ = _ ∧ readLE call.mem _ _ = _ ∧ readLE call.mem _ _ = _
      rw [after]
      simp (disch := decide) only [clearSignature, store64, DisjointRead.read_field,
        Scan.read_eight, true_and]
    intro p k gap
    exact (writes p k (gap.storeField 0 64 (by decide))).trans (copied.frame p k gap)

/-- A matched, well-sized key reaches the allocation return with a
fresh signature region and the original vectors available. -/
theorem AtChecker.allocateSignature (h : AtChecker hash signature key ptr address array s t w)
    (size : hash.length = 20) (good : Spend.HasKeyShape key)
    (space : BeforeBuffer ptr address array signature key)
    (pos : 0 < signature.length) (bound : signature.length ≤ 520) :
    ∃ out, CheckerAllocated hash signature key ptr address array t.regs w out := by
  exact h.ready.allocateSignature size good space pos bound

/-- The copy preceding this allocation moved a key of a supported size,
so the key owns a payload. -/
theorem CheckerAllocated.keyed
    (h : CheckerAllocated hash signature key ptr address array r s t) : 0 < key.length := by
  obtain ⟨_, _, copied, _⟩ := h.path
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, len, _⟩ := copied.path
  omega

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
