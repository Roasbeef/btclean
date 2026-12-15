import BtcLean.Impl.ISA.X86.EngineWitnessPatternWords
import BtcLean.Impl.ISA.X86.ExecutePatternReturn

/-!
  # Returning the encoded signature to removeSignature

  Checked claims:
  * The real RET and saved BP restore the same caller at +48 with
    all three result registers and the original locking script.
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

/-- The returned pattern, original caller, script header and code all
refer to the final state of this encoder run. -/
structure PatternOutput (j : State) (bytes : List UInt8) (z1 z2 : State) : Prop where
  /-- The last step decodes and executes the actual RET. -/
  ret : Returns permissions z1 (· = z2)
  /-- The +48 address is immediately after the call to pushEncoding. -/
  pc : z2.pc = btcdAMD64RemoveSignatureBase + 48
  /-- The stack and thread belong to the same outer caller. -/
  caller : z2.regs 4 = patternSP + 8 ∧ z2.regs 5 = patternSP + 56 ∧
    z2.regs 14 = 0x6000 ∧ z2.fsBase = j.fsBase ∧ z2.regs 46 = 0 ∧ z2.regs 47 = 0
  /-- The encoder returns a slice of the exact encoded length. -/
  args : z2.regs 0 = patternPtr ∧ z2.regs 3 = word (Script.pushEncoding bytes).length ∧
    z2.regs 1 = word (Script.pushEncoding bytes).length
  /-- The epilogue performs no writes. -/
  mem : z2.mem = z1.mem
  /-- The removal helper's own frame pointer remains available. -/
  helper : readLE z2.mem (patternSP + 56) 8 = removalSP + 160
  /-- The return to the base verifier is still on the stack. -/
  outer : readLE z2.mem removalSP 8 = btcdAMD64BaseSigVerifierVerifyBase + 69
  /-- The caller still has its unmodified 25-byte locking program. -/
  program : SliceAt z2.mem (patternSP + 72) 0x9000 25 25
  /-- Every protected external byte retains its original value. -/
  kept : Core.Heap.Preserved live old 296 j.mem z2.mem
  /-- The remaining helper images and byte descriptor are installed. -/
  code : PatternCode z2.mem

/-- The protected return words and checked result loads restore the
outer caller from the exact state produced by the byte move. -/
theorem PatternCopy.finish (copy : PatternCopy signature.data dest z1)
    (start : PatternEntry j l) (request : PatternAllocation signature l k)
    (saved : PatternSaved signature j k)
    (answer : BufferGrant patternAllocSP patternPtr (patternLink signature.data.length)
      scratch k g) (fill : PatternHeader signature g o) (move : PatternMove signature j o dest) :
    ∃ z2, PatternOutput j signature.data z1 z2 := by
  have limit := saved.source.2.2.2.2
  have kept := copy.original move fill request start answer limit
  have code := copy.input.code.after (copy.kept move limit)
  have image := code.code 1 rfl
  have same := copy.saved move fill request answer limit
  have link : readLE z1.mem (patternAllocSP + 96#64) 8 = btcdAMD64RemoveSignatureBase + 48 :=
    (same patternSP (by decide) (by decide)).trans saved.first
  obtain ⟨ptr, len, cap⟩ := copy.words move limit
  obtain ⟨last, z2, trace, decoded, step, pc, sp, bp, thread, fs, lo, hi, mem, ax, bx, cx⟩ :=
    patternReturn (r := z1.regs) (f := z1.flags) (fs := z1.fsBase) image.1 image.2.1
      (readable (by decide)) copy.caller.1 link
  rw [← copy.pc] at trace
  obtain ⟨_, _, _, _, _, _, _, _, ofS, oz, oh, _⟩ := fill.state
  obtain ⟨_, _, _, _, gf, gz, gh, _⟩ := answer.caller
  obtain ⟨_, _, _, kf, kz, kh⟩ := request.stack
  obtain ⟨_, _, _, df, dz, dh⟩ := move.stack
  obtain ⟨_, _, ct, cf, cz, ch⟩ := copy.caller
  refine ⟨z2, ⟨last, z2, trace, decoded, step, rfl⟩, pc,
    ⟨sp.trans (by decide), bp.trans ((same _ (by decide) (by decide)).trans saved.encoder),
      thread.trans (ct.trans copy.input.thread), fs.trans (cf.trans (df.trans
        (ofS.trans (gf.trans (kf.trans start.stack.2.2.2.1))))),
      lo.trans (cz.trans (dz.trans (oz.trans (gz.trans kz)))),
      hi.trans (ch.trans (dh.trans (oh.trans (gh.trans kh))))⟩,
    ⟨ax.trans ptr, bx.trans len, cx.trans cap⟩, mem, ?_, ?_, ⟨?_, ?_, ?_⟩,
    mem.symm ▸ kept, mem.symm ▸ code⟩
  all_goals
    rw [mem, same]
    · first | exact saved.helper | exact saved.second | exact saved.program.1 |
        exact saved.program.2.1 | exact saved.program.2.2
    · decide
    · decide

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
