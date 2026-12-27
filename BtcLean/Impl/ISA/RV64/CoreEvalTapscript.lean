import BtcLean.Impl.ISA.RV64.CoreEvalScript

/-!
  # A whole tapscript in Core RV64 EvalScript

  In a tapscript only OP_CHECKSIG, OP_CHECKSIGVERIFY and OP_CHECKSIGADD need
  more than `EvalAround`: they call the checker for Schnorr signatures. Here
  their proofs are premises about the present call. The proofs of all other
  opcodes hold for every call.

  Checked claims:
  * `evalTapscript`: with these proofs EvalScript has the result of the
    reference interpreter on every tapscript of at most 4000000 bytes and every
    stack of at most 1000 elements, unless the reference stops at a number
    that is too long.
  * The storage requests are bounded by the size of the script.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Spend (longPushes)
open BtcLean.Script (Context CheckContext)
open BtcLean.Secp256k1 (Point)
open CoreSpend hiding Linked

/-- OP_CHECKSIG, OP_CHECKSIGVERIFY and OP_CHECKSIGADD. A tapscript checks a
Schnorr signature with them, the older versions an ECDSA signature. -/
def signingOpcodes : List UInt8 := [0xac, 0xad, 0xba]

/-- In the call `E`, wherever its reader stands, the handlers of the three
signature opcodes have the result of the reference and make at most `cost`
requests for storage each. -/
def SigningRuns (p : Permissions) (H : Heap (Data p)) (lib : Library) (S : Word × Nat)
    (base start : Memory) (E : EvalCall) (c : Context) (mine : List (Word × Nat))
    (cost : Nat) : Prop :=
  ∀ z, ∀ op ∈ signingOpcodes, OpcodeRun p H lib S base start (E.at_ z) c mine cost op

/-- The storage requests for a tapscript of `size` bytes if one opcode makes
at most `cost` requests. -/
def tapscriptNeed (cost size : Nat) : Nat := (cost + 1) * size + longPushes size

/-- A longer script needs no fewer requests. -/
theorem tapscriptNeed_mono {cost size more : Nat} (le : size ≤ more) :
    tapscriptNeed cost size ≤ tapscriptNeed cost more :=
  Nat.add_le_add (Nat.mul_le_mul_left _ le) (Nat.div_le_div_right le)

/-- The room for the loop, with the parts apart. -/
theorem tapscriptNeed_room (k cost size more : Nat) : k + (tapscriptNeed cost size + more) =
    k + (cost + 1) * size + longPushes size + more := by
  unfold tapscriptNeed
  omega

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base : Memory} {cell exec out table tx cache : Word} {E : EvalCall}
  {mine : List (Word × Nat)} {k cap cost : Nat} {rows : List StackRow} {u : State}
  {post : State → Prop} {ctx : CheckContext} {c : Context} {encode : Point → Vector UInt8 64}
  {pair : Nat → Nat → Vector UInt8 64} {weight : Int}

/-- EvalScript has the result of the reference interpreter on a tapscript. -/
theorem evalTapscript (common : ∀ op ∉ signingOpcodes, OpcodeRuns cost op)
    (around : EvalAround p H lib S base u.mem cell E table tx cache ctx c encode pair)
    (signing : SigningRuns p H lib S base u.mem E c mine cost)
    (entry : EvalEntry p H S base E exec out cap rows mine
      (k + (tapscriptNeed cost E.code.length + wide rows.length)) u)
    (tap : TapEntry u.mem E weight) (low : 0 ≤ weight) (high : weight < 2 ^ 63)
    (few : rows.length ≤ 4000000)
    (numbers : Script.eval c.flags c.sigVersion c.checker weight E.code (stackItems rows) ≠
      .error .invalidNumber)
    (next : ∀ v out cap rows', EvalDone p H S base u.mem E mine k
      (Script.eval c.flags c.sigVersion c.checker weight E.code (stackItems rows))
      out cap rows' v → Served p lib post v) : Served p lib post u :=
  evalCall (P := fun _ => True) (cost := fun _ => cost)
    (fun z op _ => if mem : op ∈ signingOpcodes then signing z op mem
      else OpcodeRuns.run (common op mem) (around.at_ z))
    around (by rwa [← tapscriptNeed_room]) (fun _ => ⟨tap, low, high⟩)
    (.uniform (fun _ => trivial) E.code) few numbers next

end BtcLean.Impl.ISA.RV64.CoreEval
