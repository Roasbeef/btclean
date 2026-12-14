import BtcLean.Impl.ISA.X86.EngineWitnessHashRequest

/-!
  # The x86-64 btcd caller with the hash routines in memory

  Install the executable hash routines and the Go array
  descriptor in addition to the existing opcodeHash160 fixture.
  Earlier callers keep their original byte layouts.

  Checked claims:
  * All linked segments and the selected script slices fit in order.
  * The hash routines and the digest and byte descriptors
    are protected outside the caller frame.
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

/-- The hash routines fit between makeslice and executeOpcode.
The array descriptor follows the byte descriptor. -/
def images : List Segment :=
  HashLayout.images.take 3 ++
    [.image btcdAMD64Sha256Base btcdAMD64Sha256,
      .image btcdAMD64RipemdWriteBase btcdAMD64RipemdWrite,
      .image btcdAMD64RipemdSumBase btcdAMD64RipemdSum,
      .image btcdAMD64Ripemd160Base btcdAMD64Ripemd160,
      .image btcdAMD64Hash160Base btcdAMD64Hash160] ++
    (HashLayout.images.drop 3).take 17 ++
    .image btcdAMD64DigestTypeBase btcdAMD64DigestType :: HashLayout.images.drop 20

/-- The caller's selected input and both scripts precede the images. -/
def parts (i count : Nat) (sig pk : List UInt8) : List Segment :=
  SplitFixture.parts i count sig pk images

/-- The installed segments are disjoint, including the added text. -/
theorem ordered (valid : i < count) (fit : count ≤ 2 ^ 21)
    (small : sig.length ≤ 10000) (size : pk.length ≤ 10000) :
    Segment.ordered 0 (parts i count sig pk) = true :=
  SplitFixture.ordered valid fit small size (by decide +kernel)

/-- The constructor and both scripts use the same initialized memory. -/
def memory (i count : Nat) (sig pk : List UInt8) : Memory :=
  Segment.load (parts i count sig pk)

/-- The selected input supplies the unlocking header with its actual length. -/
def entry (valid : i < count) (fit : count ≤ 2 ^ 21)
    (small : sig.length ≤ 10000) (size : pk.length ≤ 10000) :
    Spend.Entry (UserSpan permissions.readable) (memory i count sig pk) old
      (Split.regs i pk 7) (Split.regs i pk 6) i count sig.length :=
  SplitFixture.entry valid fit (ordered valid fit small size)
    (fun _ _ hi => readable (hi.trans (by decide)))

/-- A previously installed symbol retains its permissions and
protection at its new index in this layout. -/
theorem reload {m : Memory} (ok : Segment.ordered 0 (parts i count sig pk) = true)
    {a : Word} {text : Array (BitVec 8)} {access : Prop}
    (j : Nat) (idx : (parts i count sig pk)[j]? = some (.image a text))
    (prior : Loaded live old m a text access) :
    Loaded live old (memory i count sig pk) a text access :=
  ⟨Segment.mapped ok idx, prior.2⟩

/-- The linked code at the supplied index is executable at user
addresses and remains live through constructor and dispatcher calls. -/
theorem code (ok : Segment.ordered 0 (parts i count sig pk) = true)
    {a : Word} {bytes : Array (BitVec 8)}
    (j : Nat) (idx : (parts i count sig pk)[j]? = some (.image a bytes))
    (bounds : 0x400000 ≤ a.toNat ∧ a.toNat + bytes.size ≤ 0x800000) :
    Loaded live old (memory i count sig pk) a bytes
      (UserSpan permissions.executable a bytes.size) := by
  have after : old.toNat + 296 ≤ a.toNat := le_trans (by decide) bounds.1
  refine ⟨Segment.mapped ok idx, interval (by omega) ?_, high (by omega) (by omega),
    separate (by decide) (by omega) (.inl after)⟩
  intro x start last
  exact ⟨by omega, bounds.1.trans start, last.trans_le bounds.2⟩

/-- The complete array descriptor and its element type are readable
and protected at the addresses in this pinned binary. -/
theorem types (ok : Segment.ordered 0 (parts i count sig pk) = true) :
    Loaded live old (memory i count sig pk) btcdAMD64DigestTypeBase btcdAMD64DigestType
      (UserSpan permissions.readable btcdAMD64DigestTypeBase btcdAMD64DigestType.size) ∧
    Loaded live old (memory i count sig pk) btcdAMD64ByteTypeBase btcdAMD64ByteType
      (UserSpan permissions.readable btcdAMD64ByteTypeBase btcdAMD64ByteType.size) :=
  ⟨⟨Segment.mapped (i := 35) ok rfl, readable (by decide +kernel),
    high (by decide) (by decide +kernel),
    separate (by decide) (by decide +kernel) (.inl (by decide))⟩,
    reload ok 34 rfl (descriptor 35 rfl (by decide +kernel))⟩

/-- Both hash functions are installed before the constructor starts. -/
theorem hashes (ok : Segment.ordered 0 (parts i count sig pk) = true) :
    Loaded live old (memory i count sig pk) btcdAMD64Hash160Base btcdAMD64Hash160
      (UserSpan permissions.executable btcdAMD64Hash160Base btcdAMD64Hash160.size) ∧
    Loaded live old (memory i count sig pk) btcdAMD64Sha256Base btcdAMD64Sha256
      (UserSpan permissions.executable btcdAMD64Sha256Base btcdAMD64Sha256.size) :=
  ⟨code ok 17 rfl (by decide +kernel), code ok 13 rfl (by decide +kernel)⟩

end BtcLean.Impl.ISA.X86.EngineWitness.DigestLayout
