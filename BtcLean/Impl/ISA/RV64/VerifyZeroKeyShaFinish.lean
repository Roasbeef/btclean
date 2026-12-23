import BtcLean.Impl.ISA.RV64.VerifyZeroKeyShaWrite

/-!
  # Finalizing SHA-256 on an empty key

  Checked claims:
  * The checked call uses the initialized receiver from Write.
  * The response writes the selected digest to the intermediate buffer.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

set_option maxRecDepth 65536

section

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open Verify (child)
open VerifyWitness (sp away)
open VerifySequencePool (permissions)
open VerifySequenceFixture (writable)

open Core.SequencePool (reader)
variable {sig hash signature key : List UInt8} {ptr address array fresh : Word} {x y z : State}
variable [supplied : Core.CallerMemory (BitVec 64)] {start : State → Prop}

/-- The Finalize call reached from one particular Write response. -/
structure EmptyFinalizing (sig hash signature key : List UInt8) (ptr address array fresh : Word)
    (scratch : Memory) (x z : State)
    (start : State → Prop) : Prop where
  /-- The selected input reached the first Write. -/
  writing : EmptyWriting sig hash signature key ptr address array fresh x start
  /-- The checked caller resumes from the actual response. -/
  trace : CheckedTrace permissions (afterWrite scratch x) z
  /-- The caller made no further stores. -/
  mem : z.mem = (afterWrite scratch x).mem
  /-- The caller retains all other registers. -/
  saved : ∀ j, j ∉ [1, 10, 11, 15, 20, 25] → z.regs j = (afterWrite scratch x).regs j
  /-- Finalize has the exact linked address. -/
  target : z.pc = coreRV64Sha256FinalizeBase
  /-- The return site sets up the next constructor. -/
  link : z.regs 1 = coreRV64EvalScriptBase + 13042
  /-- The interpreter stack is still active. -/
  top : z.regs 2 = child sp
  /-- The first argument points to the written receiver. -/
  context : z.regs 10 = receiver
  /-- The second argument points to the temporary. -/
  output : z.regs 11 = intermediate
  /-- The caller saves the temporary for the next Write. -/
  temp : z.regs 20 = intermediate
  /-- The caller saves the 20-byte result address. -/
  dest : z.regs 25 = reader 20
  /-- All message bytes are accounted for in the SHA state. -/
  state : Core.Sha.Buffered z.mem receiver key
  /-- The temporary is writable and disjoint from the receiver. -/
  space : Span permissions.writable intermediate 32 ∧ DisjointRead receiver 104 intermediate 32
  /-- The interpreter still contains the same instructions. -/
  image : Text.Mapped coreRV64EvalScriptBase coreRV64EvalScript z.mem
  /-- The called helpers remain available. -/
  helpers : HashText z.mem

/-- The checked interpreter accepts the vector size and calls
Finalize on the actual SHA state left by Write. -/
theorem EmptyWriting.finalizing
    (entry : EmptyWriting sig hash signature key ptr address array fresh x start)
    (scratch : Memory) :
    ∃ z, EmptyFinalizing sig hash signature key ptr address array fresh scratch x z start := by
  obtain ⟨y, hy⟩ : ∃ y, afterWrite scratch x = y := ⟨_, rfl⟩
  have buffer := entry.buffer scratch
  dsimp only at buffer
  rw [hy] at buffer
  obtain ⟨state, result, image, helpers⟩ := buffer
  have top : (afterWrite scratch x).regs 2 = child sp := entry.top
  have saved : (afterWrite scratch x).regs 8 = receiver := entry.saved
  have pc : (afterWrite scratch x).pc = coreRV64EvalScriptBase + 13016 := entry.link
  rw [hy] at top saved pc
  obtain ⟨z, run, target, link, ctx, output, temp, dest, same, mem⟩ :=
    finalizeLink image entry.exec top saved result
  rw [← pc] at run
  change CheckedTrace permissions y z at run
  refine ⟨z, entry, ?_, ?_, ?_, target, link, (same 2 (by decide)).trans top,
    ctx, output, temp, dest, ?_, ⟨writable (by decide) (by decide), away (by decide)⟩,
    run.mapped image entry.exec.2, helpers.after run⟩
  · rw [hy]; exact run
  · rw [hy]; exact mem
  · rw [hy]; exact same
  rw [mem]
  exact state

end

section

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifyWitness (away)
open Tokenizer (word)

variable {sig hash signature key : List UInt8} {ptr address array fresh : Word} {x z : State}
variable {first : Memory}
variable [supplied : Core.CallerMemory (BitVec 64)] {start : State → Prop}

/-- Both primitive calls and the checked instructions between
them leave every read outside the temporary stack range intact. -/
theorem EmptyFinalizing.frames
    (entry : EmptyFinalizing sig hash signature key ptr address array fresh
    first x z start) (scratch : Memory) :
    Scan.Framed z.mem (afterFinalize scratch z).mem 0x7000 3224 ∧
    Scan.Framed x.mem (afterFinalize scratch z).mem 0x7000 3224 := by
  have last : Scan.Framed z.mem (afterFinalize scratch z).mem 0x7000 3224 := by
    intro a n gap
    exact finalizeRead entry.context entry.output scratch
      (by simpa using gap.storeField 0 scratchSize (by decide))
      (gap.storeField 2984 104 (by decide)) (gap.storeField 3192 32 (by decide))
  refine ⟨last, fun a n gap => (last a n gap).trans ?_⟩
  rw [entry.mem]
  exact writeFrame entry.writing.context first a n gap

/-- Each byte of the returned temporary equals the corresponding
byte of the independent SHA-256 digest of the initial key. -/
theorem EmptyFinalizing.digest
    (entry : EmptyFinalizing sig hash signature key ptr address array fresh
    first x z start) (scratch : Memory) (i : Nat) (hi : i < (Sha256.sha256 key).length) :
    (afterFinalize scratch z).mem (intermediate + word i) =
      (Sha256.sha256 key)[i].toBitVec := by
  have gap : DisjointRead 0x7000 scratchSize intermediate 32 := away (by decide)
  simp only [afterFinalize, returned, entry.context, entry.output]
  exact ((scratchFrame scratch _).byte gap (hi.trans_le (Sha256.sha256_length key).le)).trans
    (entry.state.digest entry.space.2 i hi)

end

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
