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

private theorem disabled {heap : Memory} (ok : Segment.Installed heap (parts i count sig pk)) :
    readLE heap btcdAMD64Barrier 4 = 0 := by
  have zero : ∀ j : Nat, j < 8 → heap (btcdAMD64Barrier + BitVec.ofNat 64 j) =
      ((0 : Word) >>> (8 * j)).truncate 8 :=
    ok.installed (seg := .field btcdAMD64Barrier 0)
      (Segment.listed (i := 59) rfl)
  simp (disch := decide) only [readLE, zero]
  rfl

/-- Both object allocations and the constructor frame are available. -/
theorem setupIn {heap : Memory}
    (ok : Segment.Installed heap (parts i count sig pk)) :
    Setup permissions live old heap := by
  have h := EngineWitness.setup
  exact ⟨reloadIn ok 27 rfl h.engine, reloadIn ok 13 rfl h.allocator,
    reloadIn ok 49 rfl h.engineType, reloadIn ok 47 rfl h.pairType, h.flag,
    h.protectedFlag, h.separate, disabled ok, h.frame, h.read, h.write⟩

/-- The original loader specializes `setupIn` with the same installed segments. -/
theorem setup (ok : Segment.ordered 0 (parts i count sig pk) = true) :
    Setup permissions live old (memory i count sig pk) :=
  setupIn (.stock ok)

/-- The stack allocator and element descriptor are present. -/
theorem stackSetupIn {heap : Memory}
    (ok : Segment.Installed heap (parts i count sig pk)) :
    StackSetup permissions live old heap := by
  have h := EngineWitness.stackSetup
  exact ⟨reloadIn ok 15 rfl h.allocator, reloadIn ok 43 rfl h.element⟩

/-- The original loader specializes `stackSetupIn` with the same installed segments. -/
theorem stackSetup (ok : Segment.ordered 0 (parts i count sig pk) = true) :
    StackSetup permissions live old (memory i count sig pk) :=
  stackSetupIn (.stock ok)

/-- Both parser images, the guard and the complete opcode table are initialized. -/
theorem parserIn {heap : Memory}
    (ok : Segment.Installed heap (parts i count sig pk)) :
    ParserImage permissions live heap old (Split.regs i pk 14) := by
  have h := EngineWitness.unlocking.image
  have guard : readLE heap (Split.regs i pk 14 + 16) 8 = 0x7000 :=
    ok.readField (i := 6) rfl
  exact ⟨reloadIn ok 34 rfl h.parser, reloadIn ok 42 rfl h.next, h.guard, h.apart,
    by rw [guard]; decide, h.pointer, h.records, h.hits,
    live_amd64 (ok.readField (i := 58) rfl)
      (ok.records (i := 57) rfl) (ok.mapped (i := 56) rfl)⟩

/-- The original loader specializes `parserIn` with the same installed segments. -/
theorem parser (ok : Segment.ordered 0 (parts i count sig pk) = true) :
    ParserImage permissions live (memory i count sig pk) old (Split.regs i pk 14) :=
  parserIn (.stock ok)

open BtcLean.Impl.ISA.X86.Execute

/-- The images for Execute, its loop and Step are installed. -/
theorem executeCodeIn {heap : Memory}
    (ok : Segment.Installed heap (parts i count sig pk)) :
    Images permissions live old heap :=
  ⟨codeIn ok 24 rfl (by decide +kernel),
    codeIn ok 25 rfl (by decide +kernel),
    codeIn ok 23 rfl (by decide +kernel)⟩

/-- The original loader specializes `executeCodeIn` with the same installed segments. -/
theorem executeCode (ok : Segment.ordered 0 (parts i count sig pk) = true) :
    Images permissions live old (memory i count sig pk) :=
  executeCodeIn (.stock ok)

/-- The caller has both opcode dispatch functions and the indexed table. -/
theorem dispatchCodeIn {heap : Memory}
    (ok : Segment.Installed heap (parts i count sig pk)) :
    DispatchImages permissions live old heap :=
  ⟨codeIn ok 21 rfl (by decide +kernel),
    codeIn ok 33 rfl (by decide +kernel),
    reloadIn ok 55 rfl (descriptor 41 rfl (by decide +kernel)), readable (by decide)⟩

/-- The original loader specializes `dispatchCodeIn` with the same installed segments. -/
theorem dispatchCode (ok : Segment.ordered 0 (parts i count sig pk) = true) :
    DispatchImages permissions live old (memory i count sig pk) :=
  dispatchCodeIn (.stock ok)

/-- The linked DropN code and its conversion data are available. -/
theorem dropCodeIn {heap : Memory}
    (ok : Segment.Installed heap (parts i count sig pk)) :
    DropImages permissions live old heap :=
  ⟨codeIn ok 40 rfl (by decide +kernel),
    codeIn ok 12 rfl (by decide +kernel),
    reloadIn ok 53 rfl (descriptor 40 rfl (by decide +kernel))⟩

/-- The original loader specializes `dropCodeIn` with the same installed segments. -/
theorem dropCode (ok : Segment.ordered 0 (parts i count sig pk) = true) :
    DropImages permissions live old (memory i count sig pk) :=
  dropCodeIn (.stock ok)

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
      (code ok 41 rfl (by decide +kernel)) (code ok 31 rfl (by decide +kernel))
  obtain ⟨out, req, head, link, before⟩ :=
    run.allocateOn (Segment.readField (i := 6) ok rfl) image
      (code ok 39 rfl (by decide +kernel)) handler
  have src := Split.parsed (data := 0xc000) (by decide) (by decide)
    (SplitFixture.unlocking ok) unlock.parses small
  exact ⟨v, out, run.requestAt unlock src env req head link before⟩

end BtcLean.Impl.ISA.X86.EngineWitness.DigestLayout
