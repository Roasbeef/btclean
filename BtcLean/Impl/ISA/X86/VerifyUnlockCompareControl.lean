import BtcLean.Impl.ISA.X86.VerifyUnlockOperandRelease

/-!
  # The locking frame through the two EQUALVERIFY releases

  The comparison writes its own scratch and link. Each operand
  release also updates the main stack end outside the interpreter's
  1856-byte frame.

  Checked claims:
  * External objects and interpreter fields survive both releases.
  * The loaded caller and destructor come from the original fixture.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate Segment)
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

variable {u : State} {finish link : Word} {saved : Nat}

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- Executable text from the locking fixture is still mapped.
The unlocking script page does not overlap executable text. -/
theorem Source.loaded {deep : Bool} {base : Word} {code : Array (BitVec 8)}
    (source : Source hash m deep)
    (image : Mapped base code (memory (Script.payToPubKeyHashScript hash)))
    (ex : UserSpan permissions.executable base code.size) (kept : Span live base code.size)
    (hi : 0x3000 ≤ base.toNat) :
    Mapped base code m := by
  obtain ⟨sig, _, _, _, _, _, s, lock, keep⟩ := source
  have same := Core.SplitScript.frame (memory (Script.payToPubKeyHashScript hash)) sig
  have mapped := same.mapped (Core.SplitScript.apart ⟨ex.1, .inr hi⟩) image
  intro i h
  have safe := ExternalAt.text deep (ex.field i 1 h) (kept.field i 1 h)
  have eq := (keep _ _ safe).trans (lock.frame.1 _ _ safe.1)
  rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte] at eq
  apply Eq.trans _ (mapped i h)
  simpa [Split.memory, BitVec.zeroExtend, BitVec.truncate] using
    congrArg (BitVec.truncate 8) eq

/-- The original interpreter fields and external readback remain
unchanged after the comparison and any operand releases. -/
def ComparedReads (before after : Memory) : Prop :=
  (∀ a n, External a n → readLE after a n = readLE before a n) ∧
    ∀ (off : Word) n, off.toNat + n ≤ 1856 →
      readLE after (sp + off) n = readLE before (sp + off) n

omit supplied in
/-- The checked caller and the scratch response keep the same reads. -/
theorem Compared.reads
    (h : Compared hash signature key ptr address array fresh v back out) :
    ComparedReads v.mem out.mem := by
  refine ⟨fun _ _ ext => h.frame _ _ ext.2, fun off n hn => h.frame _ _ ?_⟩
  have frame : DisjointRead (scratchAt (sp - 8)) 4104 sp 1856 :=
    separate (by decide) (by decide) (by decide)
  simpa only [word, BitVec.ofNat_toNat, BitVec.setWidth_eq] using frame.field off.toNat n hn

omit supplied in
/-- Both sized deletes preserve the same reads. -/
theorem ComparedReads.after (keep : ComparedReads m v.mem)
    (h : OperandRelease v finish ptr link saved u) :
    ComparedReads m u.mem := by
  refine ⟨fun a n safe => (h.readAt (safe.2.storeField 4096 8 (by decide))
    (safe.1.2.2.1.storeField 1992 8 (by decide))).trans (keep.1 _ _ safe), ?_⟩
  intro off n hn
  have lo : DisjointRead (sp - 8) 8 sp 1856 := separate (by decide) (by decide) (by decide)
  have hi : DisjointRead (sp + 1992#64) 8 sp 1856 := separate (by decide) (by decide) (by decide)
  refine Eq.trans ?_ (keep.2 _ _ hn)
  simpa only [word, BitVec.ofNat_toNat, BitVec.setWidth_eq] using
    h.readAt (lo.field off.toNat n hn) (hi.field off.toNat n hn)

/-- The same locking script, interpreter and destructor are
available at every comparison checkpoint. -/
theorem EqualAt.loaded (h : EqualAt hash array items next entry v)
    (size : hash.length = 20) (keep : ComparedReads v.mem m) :
    Source hash m ∧ Mapped coreAMD64EvalScriptBase coreAMD64EvalScript m ∧
    Mapped coreAMD64SizedDeleteBase coreAMD64SizedDelete m ∧
    readLE m (sp + 160#64) 8 = sp + 1984#64 := by
  have kept (a n) (safe : External a n) : readLE m a n = readLE entry.mem a n := by
    rw [keep.1 _ _ safe, h.mem, Eval.charge]
    exact (safe.1.2.2.1.storeField 100 4 (by decide)).read_store _ _
  have info := h.read.frame.source.after kept
  have ok := ordered ((Spend.keyHashLength size).le.trans (by decide))
  refine ⟨info, externalCode kept h.read.frame.image (executable (by decide) (by decide +kernel))
    (held (by decide +kernel)),
    info.loaded (Segment.mappedWith (i := imageIndex coreAMD64SizedDeleteBase) ok rfl)
      (executable (by decide) (by decide +kernel)) (held (by decide +kernel)) (by decide), ?_⟩
  have away : DisjointRead (sp + 100#64) 4 (sp + 160#64) 8 :=
    separate (by decide) (by decide) (by decide)
  rw [keep.2 _ _ (by decide), h.mem, Eval.charge, away.read_store, h.read.frame.main]

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
