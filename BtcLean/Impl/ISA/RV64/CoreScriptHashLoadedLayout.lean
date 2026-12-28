import BtcLean.Impl.ISA.Core.LongUnlock
import BtcLean.Impl.ISA.Core.TagContext
import BtcLean.Impl.ISA.CoreNumberTables
import BtcLean.Impl.ISA.CoreSignatureImages
import BtcLean.Impl.ISA.CoreTaprootImages
import BtcLean.Impl.ISA.CoreTapscriptImages
import BtcLean.Impl.ISA.CoreThrowImages
import BtcLean.Impl.ISA.RV64.Access
import BtcLean.Impl.ISA.RV64.CacheCode
import BtcLean.Impl.ISA.RV64.CacheTableCode
import BtcLean.Impl.ISA.RV64.CoreCode
import BtcLean.Impl.ISA.RV64.CoreEvalCode
import BtcLean.Impl.ISA.RV64.CoreEvalHelpers
import BtcLean.Impl.ISA.RV64.CoreParserCodes
import BtcLean.Impl.ISA.RV64.CoreRipemd160.TransformCode
import BtcLean.Impl.ISA.RV64.CoreSecpService
import BtcLean.Impl.ISA.RV64.CoreSha1.TransformCode
import BtcLean.Impl.ISA.RV64.CoreSha256.TransformCode
import BtcLean.Impl.ISA.RV64.CoreTimelock
import BtcLean.Impl.ISA.RV64.CoreWitnessCode

/-!
  # The memory of a loaded RV64 VerifyScript call

  Core's functions, constants and initialized static objects lie at
  their linked addresses. Below them are the two script objects, the
  checker, the witness header, the stack guard and the stack. The
  transaction is above them and comes from the caller.

  Core has already built its static vectors and the hash contexts for the
  Taproot tags. So their guard bytes are
  one, and the table entries of the dynamic linker are filled in.

  Checked claims:
  * The parts are sorted and do not overlap, for every locking script of
    at most 10,000 bytes.
  * They leave the arguments of the checker and the transaction alone.
-/

namespace BtcLean.Impl.ISA.RV64.CoreScriptHash.Loaded

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Core.TaprootLoader (tagSegment)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment)
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend (SecpService)

set_option maxRecDepth 65536

/-- The linked functions in the order of their addresses. -/
def codes : List (Word × Array (BitVec 8)) :=
  let spend := fun k : CoreSpend.Code => (k.base, k.image)
  let eval := fun k : CoreEval.Code => (k.base, k.image)
  let help := fun k : CoreEval.Helper => (k.base, k.image)
  let lock := fun k : CoreEval.Timelock => (k.base, k.image)
  let secp := fun k : SecpService => (k.base, k.image)
  let witness := fun k : CoreWitness.Code => (k.base, k.image)
  [spend .copy, (coreRV64MemcmpPLTBase, coreRV64MemcmpPLT), spend .fill,
    (coreRV64MemmovePLTBase, coreRV64MemmovePLT), witness .release, help .copy, spend .count,
    spend .capacity, spend .insert, spend .push, help .number, help .push, eval .copy,
    spend .laxDer, (coreRV64XOnlyPubKeyCtorBase, coreRV64XOnlyPubKeyCtor),
    (coreRV64XOnlyVerifySchnorrBase, coreRV64XOnlyVerifySchnorr),
    (coreRV64ComputeTapTweakHashBase, coreRV64ComputeTapTweakHash),
    (coreRV64XOnlyCheckTapTweakBase, coreRV64XOnlyCheckTapTweak), spend .keyVerify,
    spend .strictDer, spend .keyEncoding, (coreRV64StackMoveBase, coreRV64StackMove), eval .pop,
    witness .insert, spend .delete,
    (coreRV64ComputeTapbranchHashBase, coreRV64ComputeTapbranchHash),
    (coreRV64ComputeTaprootMerkleRootBase, coreRV64ComputeTaprootMerkleRoot),
    spend .sigEncoding, spend .helper, (coreRV64ScriptNumBase, coreRV64ScriptNum), eval .eval,
    witness .script, (coreRV64ComputeTapleafHashBase, coreRV64ComputeTapleafHash),
    witness .program, eval .verify, spend .output, lock .lockTime, lock .sequence, spend .verifier,
    witness .resize, (coreRV64SignatureHashSchnorrBase, coreRV64SignatureHashSchnorr),
    (coreRV64CheckSchnorrSignatureBase, coreRV64CheckSchnorrSignature), spend .sigHash,
    spend .checker, witness .anchor, eval .scriptHash, spend .read, eval .pushOnlyFrom,
    eval .pushOnly, (coreRV64IsOpSuccessBase, coreRV64IsOpSuccess), eval .witness,
    eval .ripemdConstruct, eval .ripemdWrite, eval .ripemdFinalize, eval .sha1Construct,
    eval .sha1Write, eval .sha1Finalize, spend .shaConstruct, spend .shaWrite, spend .shaFinalize,
    spend .shaReset, secp .key, secp .compact, secp .normalize, secp .verify,
    (coreRV64SecpXOnlyParseBase, coreRV64SecpXOnlyParse),
    (coreRV64SecpXOnlyTweakCheckBase, coreRV64SecpXOnlyTweakCheck),
    (coreRV64SecpSchnorrVerifyBase, coreRV64SecpSchnorrVerify), eval .guardAcquire]

/-- Two linked functions of std::string that only a C++ exception reaches. The
loader leaves them to the caller. -/
def throwCodes : List (Word × Array (BitVec 8)) :=
  [(coreRV64StringDisposeBase, coreRV64StringDispose), (coreRV64StringNewBase, coreRV64StringNew)]

/-- The linked block functions of the hashes. The loader leaves them to the
caller. -/
def blockCodes : List Reflect.CodeNumeral :=
  [CoreRipemd160.transformCode, CoreSha1.transformCode, CoreSha256.transformCode]

/-- The linked functions that only a checker with a signature cache calls, with
the functions of the cache itself. The loader leaves them to the caller too. -/
def cacheCodes : List (Word × Array (BitVec 8)) :=
  let cache := fun k : CacheCode => (k.base, k.code)
  let table := fun k : CacheTableCode => (k.base, k.code)
  [table .fetchOr, table .fetchAnd, table .epochCheck, table .insert, cache .ecdsaEntry,
    cache .schnorrEntry, cache .get, table .set, cache .ecdsa, cache .schnorr, cache .schnorrBase]

/-- The code can be executed. The images, the scripts, the transaction and
the witness can be read. The stack with the status word and 110 TiB of address
space for the storage functions can be read and written. -/
def permissions : Permissions where
  executable x := 0x60000 ≤ x.toNat ∧ x.toNat < 0x1000000 ∧
    ((∃ c ∈ codes ++ (throwCodes ++ cacheCodes),
      c.1.toNat ≤ x.toNat ∧ x.toNat < c.1.toNat + c.2.size) ∨
      ∃ c ∈ blockCodes ++ parserCodes, c.base ≤ x.toNat ∧ x.toNat < c.base + c.size)
  readable x := 0 < x.toNat ∧ x.toNat < 0x1000000 ∨ (0x2400000 ≤ x.toNat ∧ x.toNat < 0x90000000) ∨
    0x20000000000 ≤ x.toNat ∧ x.toNat < 0x700000000000
  writable x := (0x17470 ≤ x.toNat ∧ x.toNat < 0x282d4) ∨
    0x20000000000 ≤ x.toNat ∧ x.toNat < 0x700000000000
  protectedCode := by
    rintro x ⟨low, high, -⟩ write
    omega

/-- The one byte of the vector for true. -/
def truthByte : Word := 0x12ff0

/-- The constant of IsOpSuccess. -/
def opSuccessBits : Word := 0x9b0550

/-- The constants and the initialized objects of Core. -/
def objects : List Segment :=
  [.image coreRV64InverseFiveBase coreRV64InverseFive,
    .image coreRV64InverseThreeBase coreRV64InverseThree,
    .image coreRV64VectorOverflowBase coreRV64VectorOverflow,
    .image coreRV64VectorMaxBase coreRV64VectorMax,
    .image coreRV64InverseThirteenBase coreRV64InverseThirteen,
    .image coreRV64EvalDispatchBase coreRV64EvalDispatch,
    .image coreRV64NumberDispatchBase coreRV64NumberDispatch,
    .field opSuccessBits 69833964646301697, .image coreRV64LegacyOneBase coreRV64LegacyOne,
    .image coreRV64SecpContextBase coreRV64SecpContextLoaded,
    .field (coreRV64TransactionCheckerVTableBase + 16) coreRV64TransactionCheckerRelocations[1],
    .field (coreRV64TransactionCheckerVTableBase + 24) coreRV64TransactionCheckerRelocations[2],
    .field (coreRV64TransactionCheckerVTableBase + 32) coreRV64TransactionCheckerRelocations[3],
    .field (coreRV64TransactionCheckerVTableBase + 40) coreRV64TransactionCheckerRelocations[4],
    .field (coreRV64TransactionCheckerVTableBase + 64) coreRV64TransactionCheckerRelocations[7],
    .field (coreRV64TransactionCheckerVTableBase + 72) coreRV64TransactionCheckerRelocations[8],
    .field coreRV64SecpContextSlotBase coreRV64SecpContextTarget, .field 0xd04a98 0x6028,
    .field coreRV64LegacyOneSlotBase coreRV64LegacyOneTarget,
    .field coreRV64SecpContextGOTBase coreRV64SecpContextGOTTarget,
    tagSegment coreRV64HasherTapTweak "TapTweak", tagSegment coreRV64HasherTapBranch "TapBranch",
    .field coreRV64TrueVector truthByte, .field (coreRV64TrueVector + 8) (truthByte + 1),
    .field (coreRV64TrueVector + 16) (truthByte + 1), .field coreRV64FalseVector 0,
    .field (coreRV64FalseVector + 8) 0, .field (coreRV64FalseVector + 16) 0,
    .image coreRV64ZeroGuard #[1], .field coreRV64NumberZero 0, .image coreRV64OneGuard #[1],
    .field coreRV64NumberOne 1, .image coreRV64FalseGuard #[1],
    .image coreRV64TrueGuard #[1], tagSegment coreRV64HasherTapLeaf "TapLeaf",
    .image coreRV64WitnessGuard #[1], tagSegment coreRV64HasherTapSighash "TapSighash"]

/-- Everything above the locking script. -/
def images : List Segment :=
  .image truthByte #[1] :: codes.map (fun c => .image c.1 c.2) ++ objects

/-- The parts of the memory that do not depend on the transaction. The
witness header has equal pointers if there are no witness items. -/
def parts (empty : Bool) (pk : List UInt8) : List Segment :=
  [.field 0x3000 0x10000, .field 0x301c (word (pk.length + 29)),
    .field 0x4800 (coreRV64TransactionCheckerVTableBase + 16), .field 0x4900 0x4a00,
    .field 0x4908 (if empty then 0x4a00 else 0x4a18), .field 0x6028 0xc0ffee,
    .image 0x10000 (pk.map UInt8.toBitVec).toArray] ++ images

/-- The position of a linked address in the list. -/
def imageIndex (a : Word) : Nat := (parts true []).findIdx fun seg => seg.start == a

/-- The memory at the entry. The page at 0x2000 holds the object of the
unlocking script and 0x3500000 its bytes. -/
def memory (m : Memory) (empty : Bool) (sig pk : List UInt8) : Memory :=
  Core.LongUnlock.install (Core.Legacy.Loader.memory m (parts empty pk) []) sig

variable {empty : Bool} {pk : List UInt8}

private theorem placed : Segment.ordered 0x12ff0 images = true := by decide +kernel

/-- The parts are sorted and do not overlap. -/
theorem ordered (small : pk.length ≤ 10000) : Segment.ordered 0 (parts empty pk) = true := by
  have step := placed
  change Segment.ordered 0x12ff0 (_ :: _) = true at step
  simp only [parts, List.cons_append, List.nil_append, Segment.ordered, Segment.field,
    Segment.image, List.size_toArray, List.length_map, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, ⟨by decide, ?_⟩, ?_⟩
  · rw [show (0x10000 : Word).toNat = 0x10000 from rfl]
    omega
  · change Segment.ordered (0x10000 + pk.length) (_ :: _) = true
    rw [Segment.ordered, Bool.and_eq_true, decide_eq_true_eq] at step ⊢
    exact ⟨⟨by omega, step.1.2⟩, step.2⟩

/-- They leave the arguments of the checker and the transaction alone. -/
theorem available (small : pk.length ≤ 10000) :
    (parts empty pk).all Core.Legacy.Loader.clear = true := by
  refine Core.Legacy.Loader.clear_of_script (i := 6) small ?_ rfl ?_
  · change ((parts empty []).take 6).all Core.Legacy.Loader.clear = true
    cases empty <;> decide +kernel
  · change ((parts true []).drop 7).all Core.Legacy.Loader.clear = true
    decide +kernel

end BtcLean.Impl.ISA.RV64.CoreScriptHash.Loaded
