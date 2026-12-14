import BtcLean.Impl.ISA.X86.VerifyUnlockHashReturned

/-!
  # The x86-64 interpreter frame across both hash objects

  The cursor, charge and stack argument precede the first hash
  temporary. The register saves and guard follow the last one.

  Checked claims:
  * Both parts of the frame survive all calls through HASH160.
  * The original locking interpreter still owns its return resources.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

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
open Core.SequencePool (reader)
open Scan (Framed)

variable {array fresh : Word} {last ctor back call out done : State} {heap scratch : Memory}

variable {ripemd fin wrote result : State}

open BtcLean.Impl.ISA.TokenizerImages
open Core.SequencePool (payload)
open Core.StackItems (withRegion)

variable {u t entry pop : State} {r : Nat → Word}

/-- All handler and service writes through the final digest are
confined to the stack below RSP, the local vector and hash workspace,
and the output allocation. -/
def DigestFrame (m heap : Memory) : Prop :=
  ∀ a n, DisjointRead (scratchAt (sp - 8)) 4104 a n →
    DisjointRead (sp + 960#64) 784 a n → DisjointRead (reader 20) 20 a n →
    readLE heap a n = readLE m a n

/-- A prior frame is preserved by the two SHA and RIPEMD services. -/
theorem DigestFrame.extend (initial : DigestFrame m heap)
    (sha : ShaEffects heap ripemd.mem) (ripe : RipemdEffects ripemd.mem result.mem) :
    DigestFrame m result.mem := by
  intro a n low ctx dst
  exact (ripe _ _ low (ctx.storeField 320 96 (by decide)) dst).trans
    ((sha _ _ low (ctx.storeField 528 104 (by decide)) (ctx.storeField 752 32 (by decide))).trans
      (initial _ _ low ctx dst))

/-- From the reached handler to the first SHA service, the vector
allocation, digest fill, context clear and constructor all preserve
the same protected reads. -/
theorem digestFrame {req out : State}
    (request : Eval.Hash.Requested permissions 0 sp 0x6000 array u req)
    (mem : out.mem = req.mem)
    (ready : Eval.Hash.Ready permissions coreAMD64EvalScriptBase sp (reader 20) out last)
    (path : Eval.Hash.Constructor permissions 0 sp last ctor)
    (caller : ShaFrame ctor.mem call.mem) :
    DigestFrame u.mem call.mem := by
  intro a n low ctx dst
  have link : DisjointRead (sp - 8) 8 a n := low.storeField 4096 8 (by decide)
  have temp : DisjointRead (sp + 960#64) 24 a n := by
    simpa using ctx.storeField 0 24 (by decide)
  have sha : DisjointRead (sp + 1488#64) 104 a n := ctx.storeField 528 104 (by decide)
  have slot : DisjointRead (sp - 24) 24 a n := low.storeField 4080 24 (by decide)
  rw [caller _ _ sha slot, path.readAt link sha, ready.state,
    Eval.Hash.outside _ temp dst, mem, request.readAt link temp]

/-- All the loop fields before the hash temporary and the saved
caller words above it survive. -/
theorem DigestFrame.slot (fx : DigestFrame m heap) (off : Word) (n : Nat)
    (fit : off.toNat + n ≤ 1856) (safe : off.toNat + n ≤ 960 ∨ 1784 ≤ off.toNat) :
    readLE heap (sp + off) n = readLE m (sp + off) n := by
  apply fx
  · simpa using (show DisjointRead (scratchAt (sp - 8)) 4104 sp 1856 from
      separate (by decide) (by decide) (by decide)).field off.toNat n fit
  · apply DisjointRead.atOffsets
    intro i
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  simpa using (show DisjointRead (reader 20) 20 sp 1856 from
    separate (by decide) (by decide) (by decide)).field off.toNat n fit

/-- The interpreter fields used after this handler include its
low control fields, saved registers, link, and thread guard. -/
def Retained (m heap : Memory) : Prop :=
  readLE heap (0x6000 + 40) 8 = readLE m (0x6000 + 40) 8 ∧
  ∀ off : Word, ∀ n : Nat, 64 ≤ off.toNat → off.toNat + n ≤ 1856 →
    off.toNat + n ≤ 960 ∨ 1784 ≤ off.toNat →
    readLE heap (sp + off) n = readLE m (sp + off) n

/-- The digest computation does not overwrite the control fields. -/
theorem DigestFrame.retained (fx : DigestFrame m heap) : Retained m heap := by
  refine ⟨fx _ _ ?_ ?_ ?_, fun off n _ => fx.slot off n⟩
  all_goals exact separate (by decide) (by decide) (by decide)

/-- The original locking interpreter keeps its actual return, canary,
alternate stack and reader across both hash methods. -/
theorem Retained.exit (fx : Retained m heap)
    (image : Mapped coreAMD64EvalScriptBase coreAMD64EvalScript heap)
    (frame : Eval.ExitFrame permissions m coreAMD64EvalScriptBase sp 0x6000
      (coreAMD64VerifyScriptBase + 523) (registers 9) r) :
    Eval.ExitFrame permissions heap coreAMD64EvalScriptBase sp 0x6000
      (coreAMD64VerifyScriptBase + 523) (registers 9) r := by
  have same := fx.2
  refine ⟨image, frame.exec, frame.access, frame.write, frame.stack,
    frame.kept.after ?_ fx.1 (same _ _ (by decide) (by decide) (by decide)),
    frame.safe, frame.out, frame.apart,
    (same _ _ (by decide) (by decide) (by decide)).trans frame.slot,
    (same _ _ (by decide) (by decide) (by decide)).trans frame.one,
    (same _ _ (by decide) (by decide) (by decide)).trans frame.empty,
    (same _ _ (by decide) (by decide) (by decide)).trans frame.alt,
    (same _ _ (by decide) (by decide) (by decide)).trans frame.last⟩
  intro off lo hi
  exact same _ _ (by omega) (by omega) (by omega)

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
