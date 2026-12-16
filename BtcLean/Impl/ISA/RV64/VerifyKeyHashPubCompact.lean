import BtcLean.Impl.ISA.RV64.VerifyKeyHashPubDerFrame

/-!
  # The RV64 compact initializer call

  The lax parser initializes its output before examining the DER
  length. The stores also set up the temporary 64-byte zero input.
  The context is obtained from the same two linked words as in the
  public key parser.

  Checked claims:
  * The linked call enters the compact parser with all three arguments.
  * The prologue retains both incoming signature bounds and caller state.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {ptr address array : Word}
  {hash signature key : List UInt8} {s t u v w : State} {digest : Hash256}

open BtcLean.Secp256k1
open Core.SecpParse (KeyResult keyResult keyCode keyOutput keyOutput_length ZeroResult zero)
open VerifySequenceFixture (readable writable executable)

variable {encode : Point → Vector UInt8 64} {output : List UInt8} {code : Nat}

open Core.SequencePool (signatureBuffer)
variable {a b c out : State}

/-- The DER parser has preserved the caller's unspilled registers,
the stack pointer for this frame and the guard cell address. -/
def DerLive (r q : Nat → Word) : Prop :=
  q 2 = derFrame ∧ q 19 = 0x6028 ∧ q 3 = r 3 ∧ q 4 = r 4 ∧
  q 24 = r 24 ∧ q 25 = r 25 ∧ q 26 = r 26 ∧ q 27 = r 27

/-- At the initializer, five saved registers retain the length,
input, destination, context cell and temporary array. -/
def CompactHeld (r q : Nat → Word) : Prop :=
  DerLive r q ∧ q 8 = r 12 ∧ q 9 = r 11 ∧ q 18 = sigObject ∧
  q 20 = coreRV64SecpContextSlotBase ∧ q 21 = derInput

/-- The initializer receives the static context, output object and
zeroed array. Its return link resumes at the DER length test. -/
def CompactEntry (r : Nat → Word) (t : State) : Prop :=
  t.pc = coreRV64SecpParseCompactBase ∧ t.regs 1 = coreRV64ParseDerLaxBase + 82 ∧
  t.regs 10 = coreRV64SecpContextBase ∧ t.regs 11 = sigObject ∧
  t.regs 12 = derInput ∧ CompactHeld r t.regs

/-- The linked prologue saves the incoming operands, clears the
temporary array and calls the selected compact parser. -/
theorem derCompactCall
    (mapped : Text.Mapped coreRV64ParseDerLaxBase coreRV64ParseDerLax m)
    (ex : TextAccess permissions coreRV64ParseDerLaxBase coreRV64ParseDerLax.size)
    (top : r 2 = pubFrame) (dst : r 10 = sigObject)
    (got : readLE m coreRV64SecpContextGOTBase 8 = coreRV64SecpContextSlotBase)
    (slot : readLE m coreRV64SecpContextSlotBase 8 = coreRV64SecpContextBase)
    (cell : readLE m 0xd04a98 8 = 0x6028) (guard : readLE m 0x6028 8 = 0xc0ffee) :
    CheckedArrives permissions ⟨coreRV64ParseDerLaxBase, r, m⟩
      (fun t => CompactEntry r t ∧ t.mem = derSave m r) := by
  change readLE m (coreRV64ParseDerLaxBase + (7081988#64 + -312)) 8 = _ at got
  change readLE m (coreRV64ParseDerLaxBase + 7071596#64) 8 = _ at cell
  rv_window mapped ex
  rv_stores mapped ex as first with [top]
  refine ⟨access (by decide), ?_⟩
  simp (disch := exact away (by decide)) only [DisjointRead.read_store, got]
  rv_stores first ex as second with [dst]
  refine ⟨access (by decide), ?_⟩
  simp (disch := exact away (by decide)) only [DisjointRead.read_store, slot]
  rv_stores second ex as third with []
  refine ⟨access (by decide), ?_⟩
  simp (disch := exact away (by decide)) only [DisjointRead.read_store, cell]
  rv_stores third ex as fourth with []
  refine ⟨access (by decide), ?_⟩
  simp (disch := exact away (by decide)) only [DisjointRead.read_store, guard]
  rv_stores fourth ex as current with []
  exact ⟨_, .refl, ⟨rfl, rfl, rfl, dst, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    rfl, rfl, dst, rfl, rfl⟩, rfl⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
