import BtcLean.Impl.ISA.X86.VerifyNullMethodCopy
import BtcLean.Impl.ISA.X86.VerifyNullCheckerEmpty
import BtcLean.Impl.ISA.X86.EvalCheckerReturn

/-!
  # A false x86-64 method result for every nonempty key and OP_0

  Checked claims:
  * The malformed-key and empty-signature branches both give zero to the same epilogue.
  * Neither branch changes any saved register, link or guard word after the prologue.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate Segment)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.TokenizerImages
open VerifyWitness (sp low)
open Core.SequencePool (headers)
open Eval.Checker
open Eval.Consensus (argument)

set_option maxRecDepth 65536

variable {flags : Script.Flags} {hash key : List UInt8}
  {origin start t done last target before checked entry out final first
    s u v w z sigEntry signed keyEntry middle result back prev ip : State}
  {m heap : Memory} {array : Word}
  [supplied : Core.CallerMemory (BitVec 64)]

/-- The checker reaches its epilogue with zero in RAX, the original
frame base and all saved words still available. -/
structure NullMethodDecision (entry z : State) : Prop where
  /-- The checked path begins at the target of the actual dispatch. -/
  trace : CheckedTrace permissions entry z
  /-- Both paths reach the same guard comparison. -/
  pc : z.pc = coreAMD64CheckECDSASignatureBase + 461
  /-- The thread and frame base are intact. -/
  frame : z.fsBase = 0x6000 ∧ z.regs 5 = checkerSP + 208
  /-- Signature verification is false. -/
  zero : z.regs 0 = 0
  /-- Later writes stay below the guard and six register saves. -/
  writes : Scan.Framed (checkerSaves entry) z.mem checkerSP 152

/-- A malformed key takes the direct failure. A well-shaped key
reaches the equal-bounds test on the first slot. Neither case calls
the signature allocator or verifier. -/
theorem NullMethod.decideEmpty
    (gate : NullMethod flags hash key array last out result entry)
    (pos : 0 < key.length) (limit : key.length ≤ 520) :
    ∃ z, NullMethodDecision entry z := by
  obtain ⟨t, h⟩ := gate.test pos limit
  have ex := executable (a := coreAMD64CheckECDSASignatureBase)
    (n := coreAMD64CheckECDSASignature.size) (by decide) (by decide +kernel)
  by_cases good : Spend.HasKeyShape key
  · obtain ⟨copy, copied⟩ := gate.copyPublicKey h good
    obtain ⟨_, tested, move⟩ := copied.path
    obtain ⟨_, loaded, tail⟩ := tested.path
    have pre : CheckedTrace permissions entry copy := loaded.path.trans (tail.trans move)
    have access : UserSpan permissions.readable array 96 := gate.stack.storage.2.2.1.2.1
    obtain ⟨_, z, run, pc, tls, mem, _, bp, zero⟩ :=
      Eval.Checker.emptySignature (fs := copy.fsBase) (f := copy.flags)
        (Eval.preserve pre gate.mapped.2.2.2 ex) ex copied.frame.2.1 copied.frame.1 (by decide)
        (by rw [copied.args.1]; simpa using access.field 0 16 (by decide))
        (by rw [copied.args.1]; exact copied.empty) (writable (by decide) (by decide))
    rw [← copied.pc] at run
    refine ⟨z, pre.trans run, pc, ⟨tls.trans copied.frame.2.2.1, bp⟩, zero, ?_⟩
    rw [mem]
    intro a n gap
    exact (emptySaves_frame copy.mem checkerSP a n (gap.storeField 8 32 (by decide))).trans
      (copied.writes a n gap)
  obtain ⟨_, loaded, tail⟩ := h.path
  have pre : CheckedTrace permissions entry t := loaded.path.trans tail
  obtain ⟨_, z, steps, pc, tls, same, zero, bp⟩ :=
    Eval.Checker.failure (r := t.regs) (fs := t.fsBase) (f := t.flags)
      (Eval.preserve pre gate.mapped.2.2.2 ex) ex
  rw [← h.reject good] at steps
  exact ⟨z, pre.trans steps, pc, ⟨tls.trans h.frame.2.2, bp.trans h.frame.1⟩,
    zero, by rw [same, h.mem]; exact fun _ _ _ => rfl⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
