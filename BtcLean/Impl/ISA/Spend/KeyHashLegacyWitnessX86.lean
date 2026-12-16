import BtcLean.Impl.ISA.Spend.KeyHashLegacySingleX86

/-!
  # Witnesses for btcd's x86-64 legacy digest continuation

  Choose the same zero-filled private stack at each service. The
  checked caller fixes the public inputs, parser decisions and
  selected signing arguments independently of those choices.

  Checked claims:
  * A successful key parse and a checked legacy path supply a
    concrete removal entry satisfying the continuation.
  * The signing continuation has a witness with the same hash type
    and measured arguments as the selected call.
  * The missing-output run returns the signing digest in the ABI slice.
-/

namespace BtcLean.Impl.ISA.Spend.KeyHashFixture

open BtcLean.Script BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.X86.EngineWitness
open BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

set_option maxRecDepth 65536

variable {i : Nat} {tx : Tx} {input : TxIn} {signature key : Token}
  {hash : List UInt8} {verdict : Bool}

/-- Successful key parsing lets the checked removal path supply
a concrete state satisfying its continuation. -/
theorem XLegacyThrough.witness {next : X86.State → Prop}
    (run : XLegacyThrough tx i input hash signature key verdict next)
    (passed : keyParses key.data = true) : ∃ j, next j := by
  let scratch : Memory := fun _ => 0
  obtain ⟨_, _, _, _, _, _, _, _, _, first⟩ := run
  obtain ⟨_, _, _, _, _, second⟩ := first scratch
  obtain ⟨_, _, _, _, _, third⟩ := second scratch
  obtain ⟨_, _, _, _, _, _, _, _, _, _, ready⟩ := third scratch
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, matched⟩ := ready
  obtain ⟨_, _, _, _, _, _, _, equal⟩ := matched
  obtain ⟨_, _, _, _, _, _, _, _, _, _, call⟩ := equal scratch scratch
  obtain ⟨_, _, _, _, _, _, _, parse⟩ := call
  obtain ⟨_, _, _, _, _, _, branch⟩ := parse scratch
  rw [ite_eq_left passed] at branch
  obtain ⟨_, _, _, _, sign⟩ := branch
  obtain ⟨_, _, _, _, _, _, _, _, _, j, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, rest⟩ := sign scratch
  exact ⟨j, rest⟩

/-- The reached hash call supplies the selected hash type, its
checked entry and a witness for the rest of the signing path. -/
theorem XHashThrough.witness {next : UInt8 → X86.State → Prop}
    (run : XHashThrough tx i input hash signature key verdict next)
    (passed : keyParses key.data = true) :
    ∃ j t method u, signature.data.getLast? = some method ∧
      LegacyHashAt (verifierMemory tx.body i input input.scriptSig.code.val hash)
        tx.body i hash signature.data method j t u ∧ next method u := by
  let scratch : Memory := fun _ => 0
  obtain ⟨j, _, _, _, _, _, _, build⟩ := XLegacyThrough.witness run passed
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, find⟩ := build scratch
  obtain ⟨_, _, _, _, _, _, t, _, method, u, last, entry, rest⟩ := find scratch
  exact ⟨j, t, method, u, last, entry, rest⟩

/-- The signing call reached for this input makes the allocation
and returns to the original verifier with a concrete slice. -/
def XSinglePath (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature : Token) (method : UInt8) (y : X86.State) : Prop :=
  ∃ j t u v a b,
    LegacyHashAt (verifierMemory tx.body i input input.scriptSig.code.val hash)
      tx.body i hash signature.data method j t u ∧
    SigningCut u v 75 ∧ SingleRequest v a ∧ SingleGrant (fun _ => 0) a b ∧
    SingleReturned b y

/-- Choosing a zero-filled private stack for the last allocation
gives a checked return and its exact digest at the base verifier. -/
theorem XLegacySingle.witness {method : UInt8}
    (run : XLegacySingle tx i input hash signature key method verdict)
    (passed : keyParses key.data = true) :
    ∃ y, XSinglePath tx i input hash signature method y ∧
      ShaReply.argument y.mem (y.regs 0) (y.regs 3) =
        (Sighash.legacy (keyHashCode hash signature.data) tx i method.toUInt32).bytes := by
  obtain ⟨j, t, actual, u, _, entry, eq, v, a, cut, ask, give⟩ :=
    XHashThrough.witness run passed
  subst actual
  obtain ⟨b, y, alloc, ret, digest⟩ := give (fun _ => 0)
  exact ⟨y, ⟨j, t, u, v, a, b, entry, cut, ask, alloc, ret⟩, digest⟩

end BtcLean.Impl.ISA.Spend.KeyHashFixture
