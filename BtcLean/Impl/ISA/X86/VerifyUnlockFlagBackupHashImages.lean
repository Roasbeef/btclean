import BtcLean.Impl.ISA.X86.VerifyUnlockFlagBackupHashPath
import BtcLean.Impl.ISA.X86.VerifyUnlockHashText

/-!
  # Linked hash code and data at the flagged OP_HASH160 handler

  The loader places the hash routines, both sets of initial words
  and the allocation entries in read-only memory. A single read
  comparison covers the two interpreter calls and OP_DUP growth.

  Checked claims:
  * The six hash methods and both initial vectors match the pinned bytes.
  * Both operator new and sized delete are mapped at the handler.
  * Read-only memory preservation transports all these images together.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Core
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {second : Bool} {b c s t u v : State} {ptr : Word} {n : Nat}

open VerifyWitness (low)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment interval)

variable {flags : Script.Flags} {sig hash signature key : List UInt8} {address : Word}
  {m out : Memory} {empty : Bool} {a : Word}

/-- The interpreter, hash routines, read-only constants
and allocation entries remain mapped together. -/
structure Images (m : Memory) : Prop where
  /-- The interpreter returns from both constructors and all four method calls. -/
  code : Mapped coreAMD64EvalScriptBase coreAMD64EvalScript m
  /-- Both hash objects have all three methods. -/
  text : HashText m
  /-- The SHA-256 initial state is present. -/
  sha : Mapped coreAMD64Sha256IVBase coreAMD64Sha256IV m
  /-- The RIPEMD-160 initial state is present. -/
  ripe : Mapped coreAMD64Ripemd160IVBase coreAMD64Ripemd160IV m
  /-- The linked operator new entry is present. -/
  alloc : Mapped coreAMD64OperatorNewBase coreAMD64OperatorNew m
  /-- The linked sized delete entry is present. -/
  free : Mapped coreAMD64SizedDeleteBase coreAMD64SizedDelete m

private theorem fixedSpan (lo : 0x100000 ≤ a.toNat) (hi : a.toNat + n ≤ 0x4000000) :
    Span (fun x => ¬permissions.writable x) a n := by
  apply interval (by omega)
  intro x start stop
  simp only [permissions, InArena, arenaStart, arenaSize]
  omega

/-- The complete group of images survives a transition
that preserves all nonwritable addresses. -/
theorem Images.after (h : Images m)
    (keep : Tokenizer.Keeps (fun x => ¬permissions.writable x) m out) :
    Images out := by
  refine ⟨keep.mapped ?_ h.code, h.text.after (fun text exec _ => keep.mapped
    (exec.mono fun _ hx => permissions.protectedCode _ hx.2) text),
    keep.mapped ?_ h.sha, keep.mapped ?_ h.ripe, keep.mapped ?_ h.alloc, keep.mapped ?_ h.free⟩
  all_goals exact fixedSpan (by decide) (by decide +kernel)

/-- The complete group of images survives checked execution. -/
theorem Images.path (h : Images s.mem) (run : CheckedTrace permissions s t) : Images t.mem :=
  h.after fun _ hx => run.frame hx

private theorem imageAt
    (h : AtHash flags (flagMemory m empty sig (Script.payToPubKeyHashScript hash))
      sig hash signature key ptr address s t u v)
    (size : hash.length = 20) {code : Array (BitVec 8)}
    (atIndex : (parts (Script.payToPubKeyHashScript hash))[imageIndex a]? =
      some (.image a code))
    (lo : 0x100000 ≤ a.toNat) (hi : a.toNat + code.size ≤ 0x4000000) :
    Mapped a code v.mem := by
  let supplied : CallerMemory (BitVec 64) := ⟨SequenceWitness.install m empty⟩
  have text : Mapped a code (flagMemory m empty sig (Script.payToPubKeyHashScript hash)) := by
    apply (Core.SplitScript.frame (memory (Script.payToPubKeyHashScript hash)) sig).mapped
    · exact Core.SplitScript.apart (by omega)
    exact Segment.mappedWith (ordered ((Spend.keyHashLength size).le.trans (by decide))) atIndex
  have safe : Protected live low sp (registers 9) a code.size := by
    refine ⟨held hi, ?_, ?_, fun _ => ?_⟩
    all_goals exact separate (by decide) (by omega) (.inl (le_trans (by decide) lo))
  intro i hi'
  have access := safe.field i 1 (by omega)
  have before := (h.1.reads _ _ access).trans (h.1.lock.frame.1 _ _ access)
  rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte] at before
  rw [h.2.1.path.frame ((fixedSpan lo hi).2 i hi')]
  refine Eq.trans ?_ (text i hi')
  simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) before

/-- The first two locking opcodes preserve all the loaded bytes
required for hash construction and the stack replacement. -/
theorem AtHash.images
    (h : AtHash flags (flagMemory m empty sig (Script.payToPubKeyHashScript hash))
      sig hash signature key ptr address s t u v) (size : hash.length = 20) :
    Images v.mem := by
  refine ⟨h.2.1.entry.2.2.2.1.image, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  all_goals
    apply imageAt h size
    · rfl
    · decide
    decide +kernel

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
