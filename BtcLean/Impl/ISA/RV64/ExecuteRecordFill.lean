import BtcLean.Impl.ISA.RV64.ExecuteRecordStore

/-!
  # RV64 parser writes on the successful branch

  Checked claims:
  * The linked stores and interleaved loads fill all fields from
    the original saved arguments and active registers.
  * The final loads start with the original thread, the full signature
    header and the method argument.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r q : Nat → Word}
  {sp vm ra g : Word} {s t u v : State}

set_option maxHeartbeats 2400000 in
-- The caller interleaves four reloads with fourteen decoded stores.
/-- The successful branch fills the complete local record for any script
slice in the registers, reaching
the loads for the parser's register return. -/
theorem recordFillWith {args : Nat → Word} {text length space : Word}
    (mapped : Mapped btcdRV64ParseBaseSigVerifierBase btcdRV64ParseBaseSigVerifier m)
    (ex : TextAccess p btcdRV64ParseBaseSigVerifierBase btcdRV64ParseBaseSigVerifier.size)
    (safe : DisjointRead sp 240 btcdRV64ParseBaseSigVerifierBase btcdRV64ParseBaseSigVerifier.size)
    (write : Span p.writable sp 240) (aligned : sp.toNat % 8 = 0)
    (read : Span p.readable sp 240) (top : r 2 = sp) (saved : ParserSaved m sp args)
    (engine : r 5 = args 16) (script : r 6 = text) (size : r 7 = length)
    (capacity : r 24 = space) (len : r 12 = args 14) (short : r 25 = args 14 + -1)
    (room : r 8 = args 15) :
    CheckedArrives p ⟨btcdRV64ParseBaseSigVerifierBase + 280, r, m⟩ (fun t =>
      t.pc = btcdRV64ParseBaseSigVerifierBase + 316 ∧
      t.mem = recordFields m sp args text length space (r 10) ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
      t.regs 10 = r 10 ∧ t.regs 11 = args 13 ∧ t.regs 12 = args 14 ∧
      t.regs 8 = args 15) := by
  obtain ⟨key, keyLen, keyCap, sig, _⟩ := saved
  rv_block mapped
  simp only [top, engine, store64]
  apply frameStore mapped safe write aligned (by decide) (by decide)
  intro mapped
  iterate 4
    rv_block mapped
    simp (disch := decide) only [top, store64, DisjointRead.read_field,
      key, keyLen, keyCap, sig]
    refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide), ?_⟩
    apply frameStore mapped safe write aligned (by decide) (by decide)
    intro mapped
  iterate 5
    rv_block mapped
    simp only [top, store64, short, room, script, size, capacity]
    apply frameStore mapped safe write aligned (by decide) (by decide)
    intro mapped
  rv_block mapped
  rw [top]
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  have mapped := mapped.afterStore 4 (r 10) (safe.storeField 168 4 (by decide))
  iterate 3
    rv_block mapped
    simp only [top, store64, len, room]
    apply frameStore mapped safe write aligned (by decide) (by decide)
    intro mapped
  exact ⟨_, .refl, rfl, rfl, top, rfl, rfl, rfl, len, room⟩

/-- The same for the script of the fixed witness. -/
theorem recordFill {args : Nat → Word}
    (mapped : Mapped btcdRV64ParseBaseSigVerifierBase btcdRV64ParseBaseSigVerifier m)
    (ex : TextAccess p btcdRV64ParseBaseSigVerifierBase btcdRV64ParseBaseSigVerifier.size)
    (safe : DisjointRead sp 240 btcdRV64ParseBaseSigVerifierBase btcdRV64ParseBaseSigVerifier.size)
    (write : Span p.writable sp 240) (aligned : sp.toNat % 8 = 0)
    (read : Span p.readable sp 240) (top : r 2 = sp) (saved : ParserSaved m sp args)
    (engine : r 5 = args 16) (script : r 6 = 0x9000) (size : r 7 = 25)
    (capacity : r 24 = 25) (len : r 12 = args 14) (short : r 25 = args 14 + -1)
    (room : r 8 = args 15) :
    CheckedArrives p ⟨btcdRV64ParseBaseSigVerifierBase + 280, r, m⟩ (fun t =>
      t.pc = btcdRV64ParseBaseSigVerifierBase + 316 ∧
      t.mem = recordStore m sp args (r 10) ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
      t.regs 10 = r 10 ∧ t.regs 11 = args 13 ∧ t.regs 12 = args 14 ∧
      t.regs 8 = args 15) :=
  recordFillWith mapped ex safe write aligned read top saved engine script size capacity len short
    room

end BtcLean.Impl.ISA.RV64.Execute
