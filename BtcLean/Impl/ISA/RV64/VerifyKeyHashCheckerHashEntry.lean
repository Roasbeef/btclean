import BtcLean.Impl.ISA.RV64.VerifyKeyHashCheckerHashCall

/-!
  # The RV64 signature hash entry after removing the hash mode

  The same state supplies the method, the shortened signature, the
  key, the caller fields and the script code. The instruction trace
  ends before the first instruction of SignatureHash.

  Checked claims:
  * Removing the mode leaves the payload bytes in the vector and
    preserves its original capacity, the local key and the script code.
  * The mode passed to SignatureHash is the final original byte.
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

variable {method : UInt8}

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The reached callee has the full base-mode argument list, the
original script and key, and a signature vector without its mode byte. -/
structure AtSignatureHash (hash signature key : List UInt8) (ptr address array : Word)
    (r q : Nat → Word) (method : UInt8) (s t : State) : Prop where
  /-- The mode load and argument setup use one checked instruction trace. -/
  path : CheckedTrace permissions s t
  /-- The next PC is the linked signature hash routine. -/
  pc : t.pc = coreRV64SignatureHashBase
  /-- Every input register comes from the same checker invocation. -/
  args : HashArgs method t.mem t.regs
  /-- The checker retains all pointers needed by the next signature check. -/
  liveAt : CheckerLive q t.regs ∧ t.regs 8 = 0x4800 ∧ t.regs 9 = deleteFrame + 8 ∧
    t.regs 19 = checkFrame + 56 ∧ t.regs 21 = deleteFrame + 32 ∧ t.regs 22 = checkedKey
  /-- The only two writes update the same logical end pointer. -/
  mem : t.mem = takeMode s.mem signature.length
  /-- The local vector excludes the hash mode from its logical length. -/
  fields : SignatureFields t.mem signature.length (signatureBuffer + word signature.dropLast.length)
  /-- The entire remaining range is the original signature payload. -/
  payload : Core.ScriptRange t.mem signatureBuffer
    (signatureBuffer + word signature.dropLast.length) signature.dropLast
  /-- The copied key and the script used for hashing remain available. -/
  memory : CheckerMemory hash signature key ptr address array r q t.mem

omit supplied in
/-- The capacity and start pointers survive the two end-pointer
writes and the new end points at the old last byte. -/
theorem SignatureFields.shorten (h : SignatureFields m n signatureBuffer) :
    SignatureFields (takeMode m n) n (signatureBuffer + word n + -1) := by
  have frame := takeMode_frame m n
  refine ⟨(frame _ _ (away (by decide))).trans h.1, ?_,
    (frame _ _ (away (by decide))).trans h.2.2⟩
  rw [takeMode, Scan.read_eight]

/-- The linked checker passes the final byte of this signature and
the same live script code to SignatureHash. -/
theorem CheckerTransferred.callHashWith {bits : Word}
    (h : CheckerTransferred hash signature key ptr address array r q s t)
    (args : CheckerArgsWith array q bits) (size : hash.length = 20)
    (last : signature.getLast? = some method) (pos : 0 < signature.length)
    (bound : signature.length ≤ 520) (keyBound : key.length ≤ 65) :
    ∃ out, AtSignatureHash hash signature key ptr address array r q method t out := by
  have code := h.memory.inputs.image.mapped size (imageIndex coreRV64CheckECDSASignatureBase)
    (code := coreRV64CheckECDSASignature) rfl (by decide +kernel)
  have ex := executable .checkECDSA (by decide +kernel)
  obtain ⟨cut, readableByte, mode, view⟩ := signatureModeByte h.copied last bound
  obtain ⟨a, run, pc, byte, liveAt, after⟩ :=
    checkerTakeMode code ex h.held args.2.2.2.2.2.1 pos bound readableByte mode
  rw [← h.pc] at run
  obtain ⟨u, steps, site, inputs, keptRegs, obj, localSig, script, output, localKey, same⟩ :=
    checkerHashCallWith (run.mapped code ex.2) ex args liveAt byte
  rw [← pc] at steps
  have mem := same.trans after
  have frame : Framed t.mem u.mem (deleteFrame + 16) 8 := mem.symm ▸ takeMode_frame _ _
  have low : Framed t.mem u.mem deleteFrame 64 :=
    fun _ _ gap => frame _ _ (gap.storeField 16 8 (by decide))
  refine ⟨u, run.trans steps, site, same.symm ▸ inputs,
    ⟨keptRegs, obj, localSig, script, output, localKey⟩, mem, ?_, ?_,
    h.memory.low low size keyBound⟩
  · rw [mem, ← cut]
    exact h.fields.shorten
  rw [← cut]
  have gap : DisjointRead (deleteFrame + 16) 8 signatureBuffer 520 := away (by decide)
  exact view.after fun _ hi => frame.byte gap
    (hi.trans_le (by rw [List.length_dropLast]; omega))

/-- The linked checker passes the final byte of this signature and
the same live script code to SignatureHash. -/
theorem CheckerTransferred.callHash
    (h : CheckerTransferred hash signature key ptr address array r q s t)
    (args : CheckerArgs array q) (size : hash.length = 20)
    (last : signature.getLast? = some method) (pos : 0 < signature.length)
    (bound : signature.length ≤ 520) (keyBound : key.length ≤ 65) :
    ∃ out, AtSignatureHash hash signature key ptr address array r q method t out := by
  exact CheckerTransferred.callHashWith (bits := 0) h args size last pos bound keyBound

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
