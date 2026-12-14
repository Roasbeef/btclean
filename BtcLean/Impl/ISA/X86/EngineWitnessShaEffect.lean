import BtcLean.Impl.ISA.X86.EngineWitnessShaReply

/-!
  # Returning the x86-64 SHA-256 digest above arbitrary scratch

  Checked claims:
  * The modeled reply uses the original link, restores the caller ABI
    and protects every read above the three argument spill words.
  * The spill area agrees with the input registers and the 32 bytes
    at the new RSP equal SHA-256 of the actual unlocking payload.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment old live window separate outside initial)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

open BtcLean.Impl.ISA.RV64.NewEngine (Loaded SliceAt)

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {v out : State} {m : Memory}

open BtcLean.Impl.ISA.Scan (Framed)
variable {t u : State} {scratch : Memory}

/-- The stack above the private scratch area is independent of its contents. -/
theorem ShaCall.outside (call : ShaCall sig signature key t u) :
    Framed (shaResult u.mem (u.regs 4 + 8) (u.regs 0) (u.regs 3) (u.regs 1))
      (shaEffect scratch u) 0x7000 (shaScratch (hashFrame + 160)) := by
  rw [shaEffect, call.top]
  exact clobber_frame _ _ _

/-- The active part of caller storage begins above the digest and
the three argument spills. All lower scratch is excluded. -/
def shaLive (x : Word) : Prop :=
  shaScratch (hashFrame + 160) + 64 ≤ (x - 0x7000).toNat

/-- The primitive pops the incoming link and preserves RBP, the
goroutine, FS, XMM15 and every byte outside its possible writes. -/
theorem ShaCall.abi (call : ShaCall sig signature key t u) (scratch : Memory) :
    Next.Resumes shaLive u (resume u 0xdead (shaEffect scratch u)) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro a held
  have away : DisjointRead 0x7000 (shaScratch (hashFrame + 160) + 64) a 1 := by
    intro i hi
    have zero : i = 0 := by omega
    subst i
    rw [BitVec.add_zero]
    exact held
  simpa [word, resume] using (call.effect scratch).byte away (show 0 < 1 by decide)

/-- The private scratch cannot hide any of the three saved input words. -/
theorem ShaCall.arguments (call : ShaCall sig signature key t u) (scratch : Memory) :
    SliceAt (shaEffect scratch u) (u.regs 4 + 40) (u.regs 0) (u.regs 3) (u.regs 1) := by
  have gap : DisjointRead 0x7000 (shaScratch (hashFrame + 160)) (u.regs 4 + 40) 24 := by
    rw [call.top]
    exact separate (by decide) (by decide) (by decide)
  have saved := shaResult_spills u.mem (u.regs 4 + 8) (u.regs 0) (u.regs 3) (u.regs 1)
  rw [BitVec.add_assoc] at saved
  have same := call.outside (scratch := scratch)
  exact ⟨(same _ _ (gap.field 0 8 (by decide))).trans saved.1,
    (same _ _ (gap.field 8 8 (by decide))).trans saved.2.1,
    (same _ _ (gap.field 16 8 (by decide))).trans saved.2.2⟩

/-- The modeled return contains Lean's digest of the selected key
even when arbitrary bytes overwrite the entire lower callee stack. -/
theorem ShaAt.digest (run : ShaAt m i sig h signature key u) (scratch : Memory)
    (j : Nat) (hj : j < (Sha256.sha256 key.data).length) :
    shaEffect scratch u (u.regs 4 + 8 + word j) = (Sha256.sha256 key.data)[j].toBitVec := by
  obtain ⟨⟨_, _, call⟩, _, _, bound, len, _, _, _, input⟩ := run
  have gap : DisjointRead 0x7000 (shaScratch (hashFrame + 160)) (u.regs 4 + 8) 32 := by
    rw [call.top]
    exact separate (by decide) (by decide) (by decide)
  have fit := hj.trans_le (Sha256.sha256_length key.data).le
  exact (call.outside.byte gap fit).trans (shaResult_digest _ _ len (by omega) input j hj)

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
