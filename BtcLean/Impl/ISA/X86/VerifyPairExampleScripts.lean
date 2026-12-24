import BtcLean.Impl.ISA.X86.VerifyPairExampleMemory

/-!
  # The inline locking script on the x86-64 pair path

  The verifier receives both scripts, a status pointer and the
  same TLS and caller frames as the OP_1 example. The reader's
  accessible range includes all five bytes.

  Checked claims:
  * The verifier sees initialized guards and a canonical return link.
  * The empty scriptSig and five-byte scriptPubKey have the expected
    storage representations and reader permissions.
-/

namespace BtcLean.Impl.ISA.X86.VerifyPairExample

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment separate interval)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages
open VerifyWitness (sp low regs)

set_option maxRecDepth 65536

variable {a : Word} {n : Nat}

/-- The entire linked VerifyScript symbol is mapped at bias zero. -/
theorem verifier : Mapped coreAMD64VerifyScriptBase coreAMD64VerifyScript memory :=
  Segment.mapped (i := 11) ordered rfl

private theorem guard {i : Nat} (idx : parts[i]? = some (.field a 1))
    (start : 0x29000 ≤ a.toNat) (stop : a.toNat + 1 ≤ 0x1000000) :
    Verify.Guard permissions memory sp (regs 9) a := by
  have first : memory (a + 0#64) = 1 :=
    Segment.installed ordered (Segment.listed idx) 0 (by decide : 0 < 8)
  rw [BitVec.add_zero] at first
  refine ⟨readable (by omega), ⟨?_, fun _ => ?_⟩, ?_⟩
  · exact separate (by decide) (by omega) (.inl (le_trans (by decide) start))
  · exact separate (by decide) (by omega) (.inl (le_trans (by decide) start))
  · rw [readByte, first]
    decide

/-- Both verifier and interpreter frames have the required permissions,
mapped code, TLS and initialized guard bytes. -/
theorem context : Verify.Context permissions memory 0 sp 0x6000 (regs 9) 0xc0ffee where
  text := by
    rw [Verify.part_eq]
    exact region_mapped verifier 0 873
  exec := executable (by decide) (by decide +kernel)
  safe := separate (by decide) (by decide +kernel) (by decide +kernel)
  read := readable (by decide)
  write := writable (by decide) (by decide)
  aligned := by decide
  status := fun _ => ⟨writable (by decide) (by decide),
    separate (by decide) (by decide) (by decide)⟩
  tls := readable (by decide)
  away := ⟨separate (by decide) (by decide) (by decide),
    fun _ => separate (by decide) (by decide) (by decide)⟩
  value := canary
  interp := Segment.mapped (i := 10) ordered rfl
  fetch := executable (by decide) (by decide +kernel)
  apart := separate (by decide) (by decide +kernel) (by decide +kernel)
  zero := guard (i := 23) rfl (by decide) (by decide)
  one := guard (i := 22) rfl (by decide) (by decide)
  no := guard (i := 21) rfl (by decide) (by decide)
  yes := guard (i := 20) rfl (by decide) (by decide)

/-- The empty witness static is initialized and outside the stack. -/
theorem ready : Verify.WitnessReady permissions memory 0 sp := by
  have h := guard (a := coreAMD64WitnessGuard) (i := 19) rfl (by decide) (by decide)
  exact ⟨h.1, h.2.2, h.2.1.1⟩

/-- The verifier can return to its canonical caller link. -/
theorem incoming : Verify.Link permissions memory sp (regs 9) 0x5000 :=
  ⟨readable (by decide), ⟨separate (by decide) (by decide) (by decide),
    fun _ => separate (by decide) (by decide) (by decide)⟩, link, by decide⟩

/-- The first argument points to the empty inline script. -/
theorem empty : Verify.EmptyScript permissions memory sp (regs 9) (regs 7) :=
  ⟨⟨readable (by decide), separate (by decide) (by decide) (by decide), .inl lengths.1⟩,
    separate (by decide) (by decide) (by decide),
    fun _ => separate (by decide) (by decide) (by decide)⟩

private theorem clear (fit : a.toNat + n ≤ 2 ^ 64)
    (away : a.toNat + n ≤ 0x27000 ∨ 0x29000 ≤ a.toNat) :
    (Eval.slots sp).Clear 96 a n := by
  refine ⟨separate (by decide) fit ?_, separate (by decide) fit ?_, separate (by decide) fit ?_⟩
  all_goals
    rcases away with left | right
    · exact .inr (left.trans (by decide))
    · exact .inl (le_trans (by decide) right)

private theorem reader : Eval.Reader permissions memory coreAMD64EvalScriptBase
    sp 0x6000 (regs 6) 5 where
  code := Segment.mapped (i := 13) ordered rfl
  exec := executable (by decide) (by decide +kernel)
  safe := clear (by decide +kernel) (by decide +kernel)
  script := clear (by decide) (by decide)
  byte := readable (by decide)
  read := readable (by decide)
  write := writable (by decide) (by decide)
  key := ⟨readable (by decide), clear (by decide) (by decide)⟩

/-- The second argument points to two inline pushes that the
linked reader can read without changing the script. -/
theorem locking : Verify.Locking permissions memory coreAMD64EvalScriptBase sp (regs 9) 0x6000
    (regs 6) (regs 6) (regs 6 + 5) Spend.PushExample.bytes where
  storage := .inl ⟨lengths.2, by decide, rfl⟩
  view := ⟨rfl, by decide, script⟩
  size := readable (by decide)
  ptr := readable (by decide)
  object := ⟨separate (by decide) (by decide) (by decide),
    fun _ => separate (by decide) (by decide) (by decide)⟩
  script := ⟨separate (by decide) (by decide) (by decide),
    fun _ => separate (by decide) (by decide) (by decide)⟩
  reader := reader

end BtcLean.Impl.ISA.X86.VerifyPairExample
