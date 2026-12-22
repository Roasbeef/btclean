import BtcLean.Impl.ISA.X86.VerifyNullPrefix
import BtcLean.Impl.ISA.X86.VerifyUnlockBooleanData

/-!
  # The linked comparison constants

  The null signature stays in the original first slot. The key has separate storage.

  Checked claims:
  * The actual loaded image supplies the empty and one-byte Boolean vectors.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Core.SplitScript (src)
open Core.SequencePool (headers Earlier)
open Core.StackItems (withItems Items)
open VerifyWitness (sp low)

set_option maxRecDepth 65536

variable {sig pk hash tail signature key : List UInt8} {tokens : List Script.Token}
  {m : Memory} {items : Items} {old stop ptr address : Word} {count : Nat} {v : State}

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.TokenizerImages
open Core.SequencePool (reader payload)
open Core.StackItems (withRegion)
open Eval.Payload.Sequence (occupied)

variable {array fresh : Word} {last ctor back call done ripemd fin result ended : State}
  {scratch heap : Memory} {r : Nat → Word} {a : Word} {n : Nat}

open Eval.Payload (SpareInputs SpareStack SpareCalls SpareReady withBuffer spareLive)
open Eval.Payload.Sequence (inserting spareKept)
open StackCopy (DataAllocation)

variable {loop ready copied placed : State} {dst : Word}

open Eval.Payload (SecondCall SecondPath ReadKeeps)

variable {checked next start entry : State}

open Core.StackItems (prior Contents Owned restrictFresh)

variable {invoked : State} {ret : Word}

open Scan (Framed)

variable {volatile : Nat → Word} {out first second pop : State}

open BtcLean.Impl.ISA.RV64.EngineWitness (Segment)

/-- The comparison sees the same two initialized vectors and
popstack image after both interpreters and all earlier responses. -/
theorem NullSource.globals [supplied : Core.CallerMemory (BitVec 64)] {deep : Bool} (source :
  NullSource hash m deep) (size : hash.length = 20) :
    BooleanData m ∧ Mapped coreAMD64PopStackBase coreAMD64PopStack m := by
  have base := booleanData ((Spend.keyHashLength size).le.trans (by decide))
  refine ⟨?_, source.loaded base.2 (executable (by decide) (by decide +kernel))
    (held (by decide +kernel)) (by decide)⟩
  obtain ⟨sig, _, _, _, lock, keep⟩ := source
  have same := Core.SplitScript.frame (memory (Script.payToPubKeyHashScript hash)) sig
  have high (a : Word) (n : Nat) (lo : 0xfc0000 ≤ a.toNat) (fit : a.toNat + n ≤ 0x4000000) :
      readLE m a n = readLE (memory (Script.payToPubKeyHashScript hash)) a n := by
    have lower (z : Nat) (hz : z ≤ 0xfc0000) : z ≤ a.toNat := hz.trans lo
    have safe : ExternalAt deep a n :=
      ⟨⟨held fit, separate (by decide) (by omega) (.inl (lower _ (by decide))),
        separate (by decide) (by omega) (.inl (lower _ (by decide))),
        fun _ => separate (by decide) (by omega) (.inl (lower _ (by decide)))⟩,
        by cases deep <;> exact separate (by decide) (by omega) (.inl (lower _ (by decide)))⟩
    exact (keep _ _ safe).trans ((lock.frame.1 _ _ safe.1).trans
      (same _ _ (Core.SplitScript.apart ⟨by omega, .inr (by omega)⟩)))
  obtain ⟨⟨yes, data⟩, no, _⟩ := base.1
  refine ⟨⟨?_, ?_⟩, ?_, by simp⟩
  · simp (disch := decide) only [Core.Output.Header, high]
    exact yes
  · intro i hi
    have : i = 0 := by simpa using hi
    subst i
    have eq := high (truthByte + word 0) 1 (by decide) (by decide)
    rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte] at eq
    exact (by simpa [BitVec.zeroExtend, BitVec.truncate] using
      congrArg (BitVec.truncate 8) eq : m (truthByte + word 0) = _).trans (data _ hi)
  simp (disch := decide) only [Core.Output.Header, high]
  exact no

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
