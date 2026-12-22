import BtcLean.Impl.ISA.X86.EngineWitnessVerifierHeader

/-!
  # The selected x86-64 verifier arguments

  Checked claims:
  * The caller uses only its saved words, the script fields and the returned tag.
  * A parse error reaches the error return path with both interface
    words intact. Success selects all locking bytes and the signature
    prefix, preserving the hash method and the original transaction.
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


variable {method : UInt8}

/-- The parsed interface selects the material to be written to the caller's
record. The failure branch does not need a script lookup. -/
structure VerifierSelected (out w y : State) : Prop where
  /-- The actual parser return begins the selection. -/
  path : CheckedTrace permissions w y
  /-- No bytes change before the caller selects its result storage. -/
  mem : y.mem = w.mem
  /-- The caller's stack, frame, thread and zero vector are preserved. -/
  frame : y.regs 4 = parserFrame + 8 ∧ y.regs 5 = w.regs 5 ∧ y.regs 14 = w.regs 14 ∧
    y.fsBase = w.fsBase ∧ y.regs 46 = w.regs 46 ∧ y.regs 47 = w.regs 47
  /-- The original method and error tag survive both branches. -/
  values : y.regs 0 = w.regs 0 ∧ y.regs 3 = w.regs 3
  /-- On success the original receiver and the script, signature and
  prefix sizes are present. Otherwise the second error word is preserved. -/
  arm : if w.regs 3 = 0 then
    y.pc = btcdAMD64ParseBaseSigVerifierBase + 252 ∧
    y.regs 1 = window 0 ∧ y.regs 2 = 0x9000 ∧ y.regs 7 = 25 ∧ y.regs 11 = 25 ∧
    y.regs 6 = out.regs 6 ∧ y.regs 10 = out.regs 6 + -1 ∧ y.regs 8 = out.regs 8
  else y.pc = btcdAMD64ParseBaseSigVerifierBase + 423 ∧ y.regs 1 = w.regs 1

/-- The checked caller reaches the actual branch for the parser's tag,
using the same transaction and argument frame across both services. -/
theorem ParseReturned.chooseWith (run : ParseReturned out u w method signature key)
    (caller : ParserPath v out) (engine : out.regs 9 = window 0)
    (text : Loaded live old out.mem btcdAMD64ParseBaseSigVerifierBase btcdAMD64ParseBaseSigVerifier
      (UserSpan permissions.executable btcdAMD64ParseBaseSigVerifierBase
        btcdAMD64ParseBaseSigVerifier.size))
    (fits : (out.regs 6 + -1).toNat ≤ (out.regs 8).toNat)
    (scripts : SliceAt w.mem (window 0 + 128) (window 1) 2 2)
    (active : readLE w.mem (window 0 + 152) 8 = 1)
    (script : SliceAt w.mem (window 1 + 24) 0x9000 25 25)
    (zero : readLE w.mem (window 0 + 168) 8 = 0) :
    ∃ y, VerifierSelected out w y := by
  obtain ⟨pc, top, _, _, _, _, _, mem, _⟩ := run.regs
  have code := text.after run.start.1.kept
  rw [← mem] at code
  obtain ⟨_, x, branch, regs, same, seg, next⟩ :=
    selectRecord (r := w.regs) (f := w.flags) (fs := w.fsBase) code.1 code.2.1
  rw [← pc] at branch
  have path : CheckedTrace permissions w x := branch
  have stack : x.regs 4 = parserFrame + 8 := by rw [regs]; exact top
  by_cases nil : w.regs 3 = 0
  · rw [ite_eq_left nil] at next
    obtain ⟨count, cap, vm⟩ := run.callerWith caller engine
    obtain ⟨_, y, proceed, done, rsp, bp, g, lo, hi, heap, fs, ax, bx, cx, dx,
      n, room, len, short, capacity⟩ := selectFields (f := x.flags) (fs := x.fsBase)
      (same.symm ▸ code.1) code.2.1 stack (readable (by decide))
      (vm := window 0) (main := window 1) (ptr := 0x9000)
      (readable (by decide)) (readable (by decide))
      (same.symm ▸ vm) (same.symm ▸ scripts) (same.symm ▸ active)
      (same.symm ▸ script) (same.symm ▸ zero) (same.symm ▸ count) (same.symm ▸ cap)
      fits
    rw [← next] at proceed
    rw [regs] at bp g lo hi ax bx
    refine ⟨y, path.trans proceed, heap.trans same, ⟨rsp, bp, g, fs.trans seg, lo, hi⟩,
      ⟨ax, bx⟩, ?_⟩
    rw [ite_eq_left nil]
    exact ⟨done, cx, dx, n, room, len, short, capacity⟩
  rw [ite_eq_right nil] at next
  refine ⟨x, path, same, ?_, ?_, ?_⟩
  · rw [regs]; exact ⟨top, rfl, rfl, seg, rfl, rfl⟩
  · rw [regs]; exact ⟨rfl, rfl⟩
  rw [ite_eq_right nil, regs]
  exact ⟨next, rfl⟩

/-- The original clear-flag entry provides all the enclosing caller words
and the complete active script for the checked selection. -/
theorem ParseReturned.choose (run : ParseReturned out u w method signature key)
    (entry : ParserEntry m body i sig h signature key s v out)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20) :
    ∃ y, VerifierSelected out w y := by
  obtain ⟨_, _, _, scripts, active, script, zero⟩ := run.header entry size
  exact run.chooseWith entry.path entry.engine (entry.code 4 rfl) (entry.prefixFits unlock)
    scripts active script zero

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
