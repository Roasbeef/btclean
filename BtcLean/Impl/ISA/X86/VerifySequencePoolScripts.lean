import BtcLean.Impl.ISA.X86.VerifySequencePoolMemory

/-!
  # The x86-64 caller and reader for any locking sequence

  Every script uses a separate allocation below the pinned images.
  The same caller guards and TLS frame apply at each byte length.

  Checked claims:
  * The verifier enters with the original link, canary and initialized guards.
  * The unlocking script is empty and the locking script has the specified bytes.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE store64 DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment separate interval)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open GetOp (UserPermit)
open Core.StackItems (Items withItems withRegion)
open Core.SequencePool
open VerifyWitness (sp low resume regs)
open Eval.Payload Eval.Payload.Sequence

set_option maxRecDepth 32768

variable [supplied : Core.CallerMemory (BitVec 64)]

variable {bytes : List UInt8} {a : Word} {n : Nat}

open BtcLean.Impl.Btcd.RiscV (readByte)

variable (small : bytes.length ≤ 10000)

include small

/-- The entire linked VerifyScript symbol is mapped at bias zero. -/
theorem verifier : Mapped coreAMD64VerifyScriptBase coreAMD64VerifyScript (memory bytes) :=
  Segment.mappedWith (i := imageIndex coreAMD64VerifyScriptBase) (ordered small) rfl

private theorem guard {i : Nat} (idx : (parts bytes)[i]? = some (.field a 1))
    (start : 0x29000 ≤ a.toNat) (stop : a.toNat + 1 ≤ 0x1000000) :
    Verify.Guard permissions (memory bytes) sp (registers 9) a := by
  have first : (memory bytes) (a + 0#64) = 1 :=
    Segment.installedWith (ordered small) (Segment.listed idx) 0 (by decide : 0 < 8)
  rw [BitVec.add_zero] at first
  refine ⟨readable (by omega), ⟨?_, fun _ => ?_⟩, ?_⟩
  · exact separate (by decide) (by omega) (.inl (le_trans (by decide) start))
  · exact separate (by decide) (by omega) (.inl (le_trans (by decide) start))
  · rw [readByte, first]
    decide

/-- Both verifier and interpreter frames have the required permissions,
mapped code, TLS and initialized guard bytes. -/
theorem context : Verify.Context permissions (memory bytes) 0 sp 0x6000 (registers 9) 0xc0ffee where
  text := by
    rw [Verify.part_eq]
    exact region_mapped (verifier small) 0 873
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
  value := (caller small).1
  interp := Segment.mappedWith (i := imageIndex coreAMD64EvalScriptBase) (ordered small) rfl
  fetch := executable (by decide) (by decide +kernel)
  apart := separate (by decide) (by decide +kernel) (by decide +kernel)
  zero := guard small (i := imageIndex coreAMD64ZeroGuard) rfl (by decide) (by decide)
  one := guard small (i := imageIndex coreAMD64OneGuard) rfl (by decide) (by decide)
  no := guard small (i := imageIndex coreAMD64FalseGuard) rfl (by decide) (by decide)
  yes := guard small (i := imageIndex coreAMD64TrueGuard) rfl (by decide) (by decide)

/-- The empty witness static is initialized and outside the stack. -/
theorem ready : Verify.WitnessReady permissions (memory bytes) 0 sp := by
  have h := guard small (a := coreAMD64WitnessGuard)
    (i := imageIndex coreAMD64WitnessGuard) rfl (by decide) (by decide)
  exact ⟨h.1, h.2.2, h.2.1.1⟩

/-- The verifier can return to its canonical caller link. -/
theorem incoming : Verify.Link permissions (memory bytes) sp (registers 9) 0x5000 :=
  ⟨readable (by decide), ⟨separate (by decide) (by decide) (by decide),
    fun _ => separate (by decide) (by decide) (by decide)⟩, (caller small).2, by decide⟩

/-- The first argument points to the empty inline script. -/
theorem empty : Verify.EmptyScript permissions (memory bytes) sp (registers 9) (registers 7) :=
  ⟨⟨readable (by decide), separate (by decide) (by decide) (by decide), .inl (scripts small).1⟩,
    separate (by decide) (by decide) (by decide),
    fun _ => separate (by decide) (by decide) (by decide)⟩

omit small supplied in
private theorem clear (fit : a.toNat + n ≤ 2 ^ 64)
    (away : a.toNat + n ≤ 0x27000 ∨ 0x29000 ≤ a.toNat) :
    (Eval.slots sp).Clear 96 a n := by
  refine ⟨separate (by decide) fit ?_, separate (by decide) fit ?_, separate (by decide) fit ?_⟩
  all_goals
    rcases away with left | right
    · exact .inr (left.trans (by decide))
    · exact .inl (le_trans (by decide) right)

private theorem readerInput : Eval.Reader permissions (memory bytes) coreAMD64EvalScriptBase
    sp 0x6000 data bytes.length where
  code := Segment.mappedWith (i := imageIndex coreAMD64GetOpBase) (ordered small) rfl
  exec := executable (by decide) (by decide +kernel)
  safe := clear (by decide +kernel) (by decide +kernel)
  script := clear (by change 0x10000 + bytes.length ≤ 2 ^ 64; omega)
      (.inl (by change 0x10000 + bytes.length ≤ 0x27000; omega))
  byte := readable (by decide)
  read := readable (by decide)
  write := writable (by decide) (by decide)
  key := ⟨readable (by decide), clear (by decide) (by decide)⟩

/-- The external locking script is accessible to the linked reader
and untouched by the verifier’s preceding writes. -/
theorem locking : Verify.Locking permissions (memory bytes) coreAMD64EvalScriptBase sp
    (registers 9) 0x6000 (registers 6) data (data + word bytes.length) bytes where
  storage := (scripts small).2.1
  view := (scripts small).2.2
  size := readable (by decide)
  ptr := readable (by decide)
  object := ⟨separate (by decide) (by decide) (by decide),
    fun _ => separate (by decide) (by decide) (by decide)⟩
  script := by
    have fit : data.toNat + bytes.length ≤ 2 ^ 64 := by
      change 0x10000 + bytes.length ≤ 2 ^ 64
      omega
    have below : data.toNat + bytes.length ≤ sp.toNat := by
      change 0x10000 + bytes.length ≤ 0x275c0
      omega
    exact ⟨separate (by decide) fit (.inr below),
      fun _ => separate (by decide) fit (.inl (by decide))⟩
  reader := readerInput small

end BtcLean.Impl.ISA.X86.Verify.SequencePool
