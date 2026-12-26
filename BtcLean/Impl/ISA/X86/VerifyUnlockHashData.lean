import BtcLean.Impl.ISA.X86.VerifyUnlockShaConstructor

/-!
  # The x86-64 SHA-256 initial words at the call site

  The loader puts both constructors' constants after the switch
  table. The data is read-only. Every checked instruction trace
  preserves it, and both interpreter calls have protected reads
  over these ranges.

  Checked claims:
  * Both IV ranges in the constructor memory agree with the pin.
  * Their addresses are distinct from all writable data.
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
open Core.SequencePool (reader)
open Core.StackItems (withRegion)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment interval)

variable {array fresh : Word} {last ctor back : State}

variable [supplied : Core.CallerMemory (BitVec 64)]

private theorem valuesAt (h : ShaCall sig hash signature key array ptr address fresh last ctor)
    (size : hash.length = 20) {a : Word} {code : Array (BitVec 8)} {idx : Nat}
    (atIndex : (parts (Script.payToPubKeyHashScript hash))[idx]? =
      some (.image a code))
    (fit : a.toNat + code.size ≤ 0x4000000) (start : 0x100000 ≤ a.toNat)
    (safe : Protected live low sp (registers 9) a code.size) :
    Mapped a code ctor.mem := by
  have text : Mapped a code (Split.memory sig (Script.payToPubKeyHashScript hash)) := by
    have same := Core.SplitScript.frame (memory (Script.payToPubKeyHashScript hash)) sig
    apply same.mapped
    · exact Core.SplitScript.apart (by omega)
    exact Segment.mappedWith (ordered ((Spend.keyHashLength size).le.trans (by decide))) atIndex
  have fixed : Span (fun x => ¬permissions.writable x) a code.size := by
    apply interval (by omega)
    intro x lo hi
    simp only [permissions, InArena, arenaStart, arenaSize]
    omega
  obtain ⟨_, _, _, _, _, _, _, copy, run, _, req, _, _, mem, _, ready, _⟩ := h.prior
  obtain ⟨_, lock, _, entry, _, kept, _⟩ := copy
  have reads := lock.readsAfterDup entry.2.2.2.2.1 kept
  intro i hi
  have access := safe.field i 1 (by omega)
  have before := (reads _ _ access).trans (lock.frame.1 _ _ access)
  rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte] at before
  have out := fixed.2 i hi
  rw [h.path.path.frame out, ready.path.frame out, mem, req.path.frame out, run.frame out]
  refine Eq.trans ?_ (text i hi)
  simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) before

/-- Both groups of initial words are still mapped when the caller
enters the SHA constructor. -/
theorem ShaCall.constants
    (h : ShaCall sig hash signature key array ptr address fresh last ctor)
    (size : hash.length = 20) :
    Mapped coreAMD64Sha256IVBase coreAMD64Sha256IV ctor.mem ∧
      Mapped coreAMD64Ripemd160IVBase coreAMD64Ripemd160IV ctor.mem := by
  refine ⟨valuesAt h size (idx := imageIndex coreAMD64Sha256IVBase) rfl (by decide) (by decide) ?_,
    valuesAt h size (idx := imageIndex coreAMD64Ripemd160IVBase) rfl (by decide) (by decide) ?_⟩
  all_goals refine ⟨held (by decide), ?_, ?_, fun _ => ?_⟩
  all_goals exact separate (by decide) (by decide) (by decide)

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
