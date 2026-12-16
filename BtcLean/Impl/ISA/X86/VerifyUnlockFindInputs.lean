import BtcLean.Impl.ISA.X86.VerifyUnlockSigPushReach
import BtcLean.Impl.ISA.X86.EvalDeletionMeasure

/-!
  # FindAndDelete input layouts

    The two local scripts have different roles. The locking program is
  always inline. The complete signature push is inline only for a
  signature of at most 27 bytes.

  Checked claims:
  * The active code image maps the linked FindAndDelete helper.
  * The actual push has the exact physical count and data pointer.
  * The locking script has count twenty-five.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open VerifyWitness (sp)
open Eval.Deletion
open BtcLean.Impl.Btcd.RiscV (storeLE)
open BtcLean.Impl.ISA.RV64 (Span)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {m : Memory} {ptr address array : Word}
  {v u entry s t z stub back done out : State}

open Eval.InlineInsert

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
variable {y x : State} {n : Nat} {link slot src dst : Word}

open Core.SequencePool (signatureBuffer)
variable {buffer : Word} {last first middle after : State}

/-- The stack pointer after six pushes and the local reservation is
192 bytes below the caller's stack pointer. -/
def findSP : Word := helperSP - 192

/-- The first argument is the caller's inline copy of the locking program. -/
def scriptCode : Word := helperSP + 48

/-- The small object stores its count directly. The external object
stores the count plus 29 in the same four bytes. -/
def physicalCount (n : Nat) : Nat := if n ≤ 28 then n else n + 29

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The preserved image includes the linked deletion routine. -/
theorem Source.findCode (src : Source hash m) (size : hash.length = 20) :
    Mapped coreAMD64FindAndDeleteBase coreAMD64FindAndDelete m := by
  have small := (Spend.keyHashLength size).le.trans (by decide : 25 ≤ 10000)
  exact src.loaded
    (RV64.EngineWitness.Segment.mappedWith (i := imageIndex coreAMD64FindAndDeleteBase)
      (ordered small) rfl)
    (executable (by decide) (by decide +kernel)) (held (by decide +kernel)) (by decide)

omit supplied in
private theorem selfAddress {a : Word} (eq : readLE m a 8 = a) :
    m a = a.truncate 8 := by
  have low : (readLE m a 8).truncate 8 = m a := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp (disch := omega) [readLE]
  rw [eq] at low
  exact low.symm

/-- The first opcode excludes an external pointer back into the
same 25-byte inline object. The size field therefore reads 25. -/
theorem AtPush.inlineCode
    (h : AtPush hash signature key ptr address array buffer s t done last) :
    readLE last.mem (scriptCode + 28) 4 = word 25 := by
  rcases h.locking.1 with ⟨count, _⟩ | ⟨_, bad⟩
  · exact count
  have opcode : last.mem (helperSP + 48) = 118 :=
    h.locking.2.contents 0 (by simp [Script.payToPubKeyHashScript])
  rw [selfAddress bad] at opcode
  exact absurd opcode (by decide)

/-- The original push representation determines both the count read
by FindAndDelete and the data address used by its comparison loop. -/
theorem BuiltPush.count
    (b : BuiltPush hash signature key ptr address array buffer v u s t done last)
    (limit : signature.length ≤ 520) :
    let n := (Script.pushEncoding signature).length
    readLE last.mem (pushObject + 28) 4 = word (physicalCount n) ∧
    (if n ≤ 28 then buffer = pushObject
      else buffer = signatureBuffer ∧ readLE last.mem pushObject 8 = signatureBuffer) := by
  have store := b.pushed.returned.storage.2
  rw [b.pushed.returned.storage.1] at store
  obtain ⟨_, _, _, _, _, _, _, _, _, _, route⟩ := b.path
  dsimp only
  rw [physicalCount]
  rcases route with ⟨short, inline, _⟩ | ⟨large, indirect, _⟩
  · have fits := Nat.le_of_not_gt (mt (Spend.signatureGrowth limit).mp (Nat.not_lt.mpr short))
    rw [ite_eq_left fits, ite_eq_left fits]
    rcases store with ⟨count, _⟩ | ⟨_, ptrEq⟩
    · exact ⟨count, inline⟩
    have src := b.pushed.returned.bytes
    rw [inline, Spend.signaturePush limit, Spend.signatureHeader_eq limit,
      ite_eq_left (by omega)] at src
    have first : last.mem pushObject = (UInt8.ofNat signature.length).toBitVec :=
      src.contents 0 (by simp)
    rw [selfAddress (ptrEq.trans inline)] at first
    have e := congrArg BitVec.toNat first
    change 48 = signature.length % 256 at e
    omega
  have big := (Spend.signatureGrowth limit).mpr large
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  rcases store with ⟨_, small, _⟩ | ⟨count, ptrEq⟩
  · omega
  exact ⟨count, indirect, ptrEq.trans indirect⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
