import BtcLean.Impl.ISA.X86.EngineWitnessSingleFrame

/-!
  # The linked return of the exceptional digest

  Checked claims:
  * The constant comes from a checked store into the fresh zeroed array.
  * The original caller receives the three result words and all 32 bytes.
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

open BtcLean.Impl.Btcd.RiscV (storeLE readLE_store64)
open BtcLean.Impl.ISA.Scan (Framed)

open BtcLean.Impl.ISA.RV64.EngineWitness (prior priorSpan)

variable {z s t u w y result : State} {left right heap : Memory}

variable {body : TxBody} {input : TxIn}

variable {method : UInt8} {b d q r a c p e : State} {scratch temp : Memory}
open BtcLean.Impl.ISA.RV64.EngineWitness (low interval)
open BtcLean.Impl.ISA.RV64 (Span)

variable {x j l k g o : State} {sp ptr ra : Word} {n : Nat}

variable {dest z1 z2 z3 : State} {bytes : List UInt8}

variable {f v1 v2 : State} {idx cut : Nat} {output : List UInt8} {changed : Bool}

variable {len : Nat}

variable {link src : Word}

/-- The exceptional hash helper returns the single 32-byte slice
written by its actual store. -/
structure SingleReturned (g y : State) : Prop where
  /-- Execution through the actual RET uses checked instructions. -/
  trace : Returns permissions g (· = y)
  /-- The real base verifier receives the result. -/
  pc : y.pc = btcdAMD64BaseSigVerifierVerifyBase + 101
  /-- The enclosing caller and goroutine resume intact. -/
  caller : y.regs 4 = removalSP + 8 ∧ y.regs 5 = removalSP + 160 ∧
    y.regs 14 = 0x6000 ∧ y.fsBase = g.fsBase ∧ y.regs 46 = 0 ∧ y.regs 47 = 0
  /-- The only memory update after allocation is the one-byte store. -/
  mem : y.mem = storeLE 1 g.mem singlePtr 1
  /-- The result pointer, length and capacity use the actual returned array. -/
  slice : y.regs 0 = singlePtr ∧ y.regs 3 = 32 ∧ y.regs 1 = 32
  /-- Reading that slice gives the exceptional legacy digest. -/
  bytes : ShaReply.argument y.mem (y.regs 0) (y.regs 3) = Script.Sighash.one.bytes

/-- The checked store changes only the first byte of the newly
allocated array. The epilogue returns that slice to the actual verifier. -/
theorem SingleGrant.returned (answer : SingleGrant scratch k g) (req : SingleRequest v k)
    (cut : SigningCut u v 75) (entry : LegacyHashAt m body i h bytes method j t u) :
    ∃ y, SingleReturned g y := by
  have code := entry.code.after (answer.kept req cut)
  have write := answer.fresh.2.1.field 0 1 (by decide)
  rw [BitVec.add_zero, ← answer.result] at write
  obtain ⟨_, b, path, next, put, regs, tls⟩ :=
    singleStore (r := g.regs) (f := g.flags) (fs := g.fsBase) code.1 code.2.1 write
  rw [← answer.pc] at path
  rw [answer.result] at put
  obtain ⟨_, top, _, thread, _, low, high, _⟩ := answer.caller
  obtain ⟨sp, _, gor, _, lo, hi⟩ := req.caller
  obtain ⟨saved, ret⟩ := answer.saved req cut entry
  have link : readLE b.mem (signingSP + 248) 8 = btcdAMD64BaseSigVerifierVerifyBase + 101 := by
    rw [put, DisjointRead.read_store (separate (by decide) (by decide) (by decide)), ret]
  have bp : readLE b.mem (signingSP + 240) 8 = removalSP + 160 := by
    rw [put, DisjointRead.read_store (separate (by decide) (by decide) (by decide)), saved]
  obtain ⟨last, y, tail, decoded, step, pc, rsp, rbp, go, fs, l, h, mem, ax, bx, cx⟩ :=
    singleReturn (r := b.regs) (f := b.flags) (fs := b.fsBase) (sp := signingSP)
      (Eval.preserve path code.1 code.2.1) code.2.1 (readable (by decide))
      (by rw [regs, top, sp]) link
  rw [← next] at tail
  rw [regs] at ax go l h
  refine ⟨y, ⟨last, y, path.trans tail, decoded, step, rfl⟩, pc,
    ⟨rsp.trans (by decide), rbp.trans bp, go.trans (thread.trans gor),
      fs.trans tls, l.trans (low.trans lo), h.trans (high.trans hi)⟩,
    mem.trans put, ⟨ax.trans answer.result, bx, cx⟩, ?_⟩
  rw [mem, put, ax, answer.result, bx]
  exact ShaReply.reads (by rw [Script.Sighash.one_bytes]; rfl)
    (by rw [Script.Sighash.one_bytes]; decide) answer.constant

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
