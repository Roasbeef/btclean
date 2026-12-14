import BtcLean.Impl.ISA.X86.EngineWitnessDigestLayout

/-!
  # The linked x86-64 key-hash caller on the digest layout

  Checked claims:
  * The added images preserve the argument fields, code, parser,
    direct call targets, jump table, guard and barrier flag.
  * The linked constructor and Execute run on this memory through
    the first checked runtime.newobject request in opcodeHash160.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.DigestLayout

open BtcLean.Impl.Btcd.RiscV (Word Memory DisjointRead readLE)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment old live high separate interval outside window)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

variable {i count : Nat} {sig pk : List UInt8}

private theorem disabled (ok : Segment.ordered 0 (parts i count sig pk) = true) :
    readLE (memory i count sig pk) btcdAMD64Barrier 4 = 0 := by
  have zero : ∀ j : Nat, j < 8 → memory i count sig pk (btcdAMD64Barrier + BitVec.ofNat 64 j) =
      ((0 : Word) >>> (8 * j)).truncate 8 :=
    Segment.installed (seg := .field btcdAMD64Barrier 0) ok
      (Segment.listed (i := 45) rfl)
  simp (disch := decide) only [readLE, zero]
  rfl

/-- Both object allocations and the constructor frame are available. -/
theorem setup (ok : Segment.ordered 0 (parts i count sig pk) = true) :
    Setup permissions live old (memory i count sig pk) := by
  have h := EngineWitness.setup
  exact ⟨reload ok 23 rfl h.engine, reload ok 11 rfl h.allocator,
    reload ok 38 rfl h.engineType, reload ok 36 rfl h.pairType, h.flag,
    h.protectedFlag, h.separate, disabled ok, h.frame, h.read, h.write⟩

/-- The stack allocator and element descriptor are present. -/
theorem stackSetup (ok : Segment.ordered 0 (parts i count sig pk) = true) :
    StackSetup permissions live old (memory i count sig pk) := by
  have h := EngineWitness.stackSetup
  exact ⟨reload ok 12 rfl h.allocator, reload ok 33 rfl h.element⟩

/-- Both parser images, the guard and the complete opcode table are initialized. -/
theorem parser (ok : Segment.ordered 0 (parts i count sig pk) = true) :
    ParserImage permissions live (memory i count sig pk) old (Split.regs i pk 14) := by
  have h := EngineWitness.unlocking.image
  have guard : readLE (memory i count sig pk) (Split.regs i pk 14 + 16) 8 = 0x7000 :=
    Segment.readField (i := 6) ok rfl
  exact ⟨reload ok 26 rfl h.parser, reload ok 32 rfl h.next, h.guard, h.apart,
    by rw [guard]; decide, h.pointer, h.records, h.hits,
    live_amd64 (Segment.readField (i := 44) ok rfl)
      (Segment.records (i := 43) ok rfl) (Segment.mapped (i := 42) ok rfl)⟩

open BtcLean.Impl.ISA.X86.Execute

/-- The images for Execute, its loop and Step are installed. -/
theorem executeCode (ok : Segment.ordered 0 (parts i count sig pk) = true) :
    Images permissions live old (memory i count sig pk) :=
  ⟨code ok 21 rfl (by decide +kernel),
    code ok 22 rfl (by decide +kernel),
    code ok 20 rfl (by decide +kernel)⟩

/-- The caller has both opcode dispatch functions and the indexed table. -/
theorem dispatchCode (ok : Segment.ordered 0 (parts i count sig pk) = true) :
    DispatchImages permissions live old (memory i count sig pk) :=
  ⟨code ok 18 rfl (by decide +kernel),
    code ok 25 rfl (by decide +kernel),
    reload ok 41 rfl (descriptor 41 rfl (by decide +kernel)), readable (by decide)⟩

/-- The linked DropN code and its conversion data are available. -/
theorem dropCode (ok : Segment.ordered 0 (parts i count sig pk) = true) :
    DropImages permissions live old (memory i count sig pk) :=
  ⟨code ok 30 rfl (by decide +kernel),
    code ok 10 rfl (by decide +kernel),
    reload ok 40 rfl (descriptor 40 rfl (by decide +kernel))⟩

open KeyHash

/-- With the additional immutable segments in place at entry,
the same caller reaches its typed request with the selected key. -/
theorem start {h : List UInt8} {signature key : Script.Token}
    (valid : i < count) (fit : count ≤ 2 ^ 21)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20) :
    ∃ v out, RequestAt (memory i count sig (Script.payToPubKeyHashScript h))
      i sig h signature key v out := by
  have small := unlock.pairLength.trans (by decide : 1050 ≤ 10000)
  have pkSmall := (keyHashLength size).le.trans (by decide : 25 ≤ 10000)
  have ok := ordered valid fit small pkSmall
  have env := setup ok
  have image := parser ok
  obtain ⟨v, run, handler⟩ :=
    mappedOn ok rfl unlock size (entry valid fit small pkSmall) rfl rfl env
      (stackSetup ok) image (executeCode ok) (dispatchCode ok) (dropCode ok)
      (code ok 31 rfl (by decide +kernel)) (code ok 24 rfl (by decide +kernel))
  obtain ⟨out, req, head, link, before⟩ :=
    run.allocateOn (Segment.readField (i := 6) ok rfl) image
      (code ok 29 rfl (by decide +kernel)) handler
  have src := Split.parsed (data := 0xc000) (by decide) (by decide)
    (SplitFixture.unlocking ok) unlock.parses small
  exact ⟨v, out, run.requestAt unlock src env req head link before⟩

end BtcLean.Impl.ISA.X86.EngineWitness.DigestLayout
