import BtcLean.Impl.ISA.X86.EngineWitnessFindExit

/-!
  # The measured x86-64 findAndDelete return

  Checked claims:
  * A hit returns a separate four-byte array, a miss the original
    25-byte script, each at the actual removal caller.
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

/-- The computed slice belongs to this scan and the same original
removal call, with the caller's saved link restored by RET. -/
structure FindReturned (h bytes : List UInt8) (s t : State) : Prop where
  /-- Only checked instructions and the bounded move occur before the epilogue. -/
  trace : ∃ u, FindTrace s u ∧ Returns permissions u (· = t)
  /-- Only the scanner's local frame and the new array can change. -/
  frame : FindFrame s.mem t.mem
  /-- Both scripts, saved links and code remain available at the caller. -/
  view : FindView h bytes t.mem
  /-- The helper returns to the next removal instruction. -/
  pc : t.pc = btcdAMD64RemoveSignatureBase + 77
  /-- The enclosing frame and goroutine resume unchanged. -/
  caller : t.regs 4 = patternSP + 8 ∧ t.regs 5 = patternSP + 56 ∧
    t.regs 14 = 0x6000 ∧ t.regs 46 = 0 ∧ t.regs 47 = 0
  /-- A match selects the new buffer. A miss keeps the original pointer. -/
  base : t.regs 0 = if bytes = h then deletedPtr else 0x9000
  /-- The length is the actual scriptCode length, with the full capacity. -/
  size : t.regs 3 = word (keyHashCode h bytes).length ∧ t.regs 1 = 25
  /-- The returned pointer names the selected script bytes. -/
  stored : ∀ i (hi : i < (keyHashCode h bytes).length),
    t.mem (t.regs 0 + word i) = (keyHashCode h bytes)[i].toBitVec

/-- The complete scan and flag-selected RET yield the exact output
of independent deletion from the original script and full signature. -/
theorem FindAt.returned (state : FindAt h bytes 0 0 [] false s) :
    ∃ t, FindReturned h bytes s t := by
  obtain ⟨v, scan, frame, last⟩ := state.scan
  obtain ⟨u, exit, upto, pc, caller, written⟩ := last.exit
  have keep := frame.trans upto
  have view := state.view.after keep
  have code := view.code.code 3 rfl
  obtain ⟨before, t, run, decoded, step, next, top, bp, thread, _, lo, hi, mem, ax, bx, cx⟩ :=
    findReturn (r := u.regs) (fs := u.fsBase) (f := u.flags) code.1 code.2.1
      (readable (by decide)) caller.1 view.slots.2.1 (decide (bytes = h))
  rw [← pc] at run
  refine ⟨t, ⟨u, scan.trans exit, before, t, run, decoded, step, rfl⟩, by rw [mem]; exact keep,
    by rw [mem]; exact view, next, ⟨top.trans (by decide), bp.trans view.slots.1,
    thread.trans caller.2.2.1, lo.trans caller.2.2.2.1, hi.trans caller.2.2.2.2⟩, ?_, ?_, ?_⟩
  all_goals
    by_cases hit : bytes = h
    · obtain ⟨ptr, len, cap, data⟩ := written (decide_eq_true hit)
      simp only [hit, decide_true, ↓reduceIte] at ax bx cx len data ⊢
      first | exact ax.trans ptr | exact ⟨bx.trans len, cx.trans cap⟩ |
        rw [mem, ax, ptr]; exact data
    obtain ⟨_, _, _, _, script, size, capacity, _⟩ := view.slots
    simp only [hit, decide_false, Bool.false_eq_true, ↓reduceIte, keyHashCode] at ax bx cx ⊢
    first | exact ax.trans script |
      exact ⟨(bx.trans size).trans (by rw [keyHashLength view.size]; rfl), cx.trans capacity⟩ |
      rw [mem, ax, script]; exact view.script

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
