import BtcLean.Impl.ISA.RV64.EngineWitnessHashRequest

/-!
  # Linked digest helpers for the RV64 btcd caller

  The selected transaction and script layout are unchanged.
  The executable images include the Hash160 helper, its SHA-256
  and RIPEMD-160 targets and both RIPEMD methods. The allocation
  and equality descriptors are read-only. The same mappings
  include the comparison helpers, both failure strings and opcodeCheckSig.

  Checked claims:
  * The segment list is ordered and contains the selected input.
  * The helper images and the [20]byte type occupy separate ranges.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.DigestLayout

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

/-- Install the digest helpers and descriptors in linked address order. -/
def parts (i count : Nat) (sig pk : List UInt8) : List Segment :=
  let images := EngineWitness.parts.drop 18
  SplitFixture.parts i count sig pk ([.image btcdRV64MemEqualBase btcdRV64MemEqual] ++
    images.take 2 ++ [.image btcdRV64ConcatString2Base btcdRV64ConcatString2] ++
    (images.drop 2).take 1 ++
    [.image btcdRV64Sha256Base btcdRV64Sha256,
     .image btcdRV64MemEqualTrampolineBase btcdRV64MemEqualTrampoline,
     .image btcdRV64NewObjectTrampolineBase btcdRV64NewObjectTrampoline,
     .image btcdRV64ConvTTrampolineBase btcdRV64ConvTTrampoline,
     .image btcdRV64Sha256TrampolineBase btcdRV64Sha256Trampoline,
     .image btcdRV64ConcatString2TrampolineBase btcdRV64ConcatString2Trampoline,
     .image btcdRV64MakeSliceTrampolineBase btcdRV64MakeSliceTrampoline,
     .image btcdRV64RipemdWriteBase btcdRV64RipemdWrite,
     .image btcdRV64RipemdSumBase btcdRV64RipemdSum,
     .image btcdRV64Ripemd160Base btcdRV64Ripemd160,
     .image btcdRV64Hash160Base btcdRV64Hash160] ++
    (images.drop 6).take 6 ++
    [.image btcdRV64AbstractVerifyBase btcdRV64AbstractVerify,
     .image btcdRV64OpcodeEqualBase btcdRV64OpcodeEqual,
     .image btcdRV64OpcodeEqualVerifyBase btcdRV64OpcodeEqualVerify,
     .image btcdRV64OpcodeHash160Base btcdRV64OpcodeHash160,
     .image btcdRV64OpcodeCheckSigBase btcdRV64OpcodeCheckSig] ++
    (images.drop 12).take 6 ++ [.image btcdRV64DupNBase btcdRV64DupN] ++
    (images.drop 18).take 3 ++
    [.image btcdRV64DigestTypeBase btcdRV64DigestType,
     .image btcdRV64TrueTypeBase btcdRV64TrueType] ++ (images.drop 21).take 3 ++
    [.image btcdRV64VerifyFailedBase btcdRV64VerifyFailed,
     .image btcdRV64EqualVerifyNameBase btcdRV64EqualVerifyName] ++ images.drop 24)

/-- The represented caller supplies the two independent script byte vectors. -/
def memory (i count : Nat) (sig pk : List UInt8) : Memory :=
  Segment.load (parts i count sig pk)

variable {i count : Nat} {sig pk : List UInt8}

/-- Every permitted caller layout has disjoint segments in address order. -/
theorem ordered (valid : i < count) (fit : count ≤ 2 ^ 21) (small : sig.length ≤ 10000)
    (pkSmall : pk.length ≤ 10000) :
    Segment.ordered 0 (parts i count sig pk) = true :=
  SplitFixture.ordered valid fit small pkSmall (by decide +kernel)

variable (ok : Segment.ordered 0 (parts i count sig pk) = true)

/-- The caller's read permissions cover the selected transaction fields. -/
def entry (valid : i < count) (fit : count ≤ 2 ^ 21) :
    Spend.Entry (DataAccess permissions.readable) (memory i count sig pk) old
      (Split.regs i pk 13) (Split.regs i pk 14) i count sig.length :=
  SplitFixture.entry valid fit ok (fun _ h size => ⟨h, readable (size.trans (by decide))⟩)

include ok

/-- A mapped symbol retains the permissions proved at its original address. -/
theorem reload {m : Memory} {a : Word} {code : Array (BitVec 8)} {access : Prop}
    (j : Nat) (idx : (parts i count sig pk)[j]? = some (.image a code))
    (prior : Loaded live old m a code access) :
    Loaded live old (memory i count sig pk) a code access :=
  ⟨Segment.mapped ok idx, prior.2⟩

/-- The linked engine sees all allocation types and a disabled write barrier. -/
theorem setup : Setup permissions live old (memory i count sig pk) ∧
    StackSetup permissions live old (memory i count sig pk) := by
  have h := EngineWitness.setup
  have s := EngineWitness.stackSetup
  refine ⟨⟨reload ok 31 rfl h.engine, reload ok 17 rfl h.jump, reload ok 12 rfl h.allocator,
    reload ok 51 rfl h.engineType, reload ok 49 rfl h.pairType, h.flag, h.protectedFlag,
    h.separate, ?_, h.frame, h.read, h.write, h.aligned⟩,
    reload ok 21 rfl s.jump, reload ok 14 rfl s.allocator, reload ok 45 rfl s.element⟩
  have zero : ∀ j : Nat, j < 8 →
      memory i count sig pk (btcdRV64Barrier + BitVec.ofNat 64 j) =
      ((0 : Word) >>> (8 * j)).truncate 8 :=
    Segment.installed (seg := .field btcdRV64Barrier 0) ok (Segment.listed (i := 59) rfl)
  simp (disch := decide) only [readLE, zero]
  rfl

/-- The runtime guard leaves the nested hash frames available. -/
theorem guard : readLE (memory i count sig pk) (Split.regs i pk 27 + 16) 8 = 0x7000 :=
  Segment.readField (i := 6) ok rfl

/-- Both parser methods use the original linked opcode and success tables. -/
theorem image : ParserImage permissions live (memory i count sig pk) old
    (Split.regs i pk 27) := by
  have h := EngineWitness.unlocking.image
  refine ⟨reload ok 38 rfl h.parser, reload ok 44 rfl h.next, h.guard, h.apart,
    by rw [guard ok]; decide, h.pointer, h.records, h.hits, ?_⟩
  exact live_rv64 (Segment.readField (i := 58) ok rfl)
    (Segment.records (i := 57) ok rfl) (Segment.mapped (i := 56) ok rfl)

/-- An installed text segment in the executable interval is available for checked steps. -/
theorem code {a : Word} {bytes : Array (BitVec 8)}
    (j : Nat) (idx : (parts i count sig pk)[j]? = some (.image a bytes))
    (fit : a.toNat % 2 = 0 ∧ 0x10000 ≤ a.toNat ∧ a.toNat + bytes.size ≤ 0x400000) :
    Loaded live old (memory i count sig pk) a bytes (TextAccess permissions a bytes.size) := by
  have after : old.toNat + 296 ≤ a.toNat := le_trans (by decide) fit.2.1
  refine ⟨Segment.mapped ok idx, ⟨fit.1, interval (by omega) ?_⟩,
    high (by omega) (by omega), separate (by decide) (by omega) (.inl after)⟩
  intro x lo hi
  exact ⟨fit.2.1.trans lo, hi.trans_le fit.2.2⟩

/-- The handler's descriptor address names the pinned read-only [20]byte array type. -/
theorem digest : Loaded live old (memory i count sig pk) btcdRV64DigestTypeBase
    btcdRV64DigestType (Span permissions.readable btcdRV64DigestTypeBase
      btcdRV64DigestType.size) :=
  ⟨Segment.mapped (i := 47) ok rfl, readable (by decide +kernel),
    high (by decide) (by decide +kernel), separate (by decide) (by decide +kernel) (by decide)⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.DigestLayout
