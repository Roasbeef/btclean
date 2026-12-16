import BtcLean.Impl.ISA.X86.EvalPubKeyLaxSequence

/-!
  # Both original INTEGER payloads

  The independent parser retains the two payloads up to the point
  where it removes zero padding and checks the scalar ranges.

  Checked claims:
  * The two original values are determined even for an oversized
    scalar or an empty payload. Syntax failures give no pair.
-/

namespace BtcLean.Impl.ISA.X86.Eval.PubKey

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Core.SecpParse
open BtcLean.Secp256k1 (natOfBytes)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {f : Flags} {r : Nat → Word}
  {base fs data : Word} {first : Bool} {a b body : List UInt8}
  {off total z : Nat}

open BtcLean.Secp256k1

/-- Read both contents using exactly the independent header rules.
Trailing bytes after the second payload are ignored. -/
def laxContents (body : List UInt8) : Option (List UInt8 × List UInt8) := do
  let rest ← sequenceBytes body
  let (left, tail) ← Der.readInteger rest
  let (right, _) ← Der.readInteger tail
  return (left, right)

/-- The independent parser computes its scalars from the original
payloads exactly when the two headers supplied both contents. -/
theorem parseLax_eq_contents (body : List UInt8) :
    Der.parseLax body = (laxContents body).map (fun pair => Der.laxValues pair.1 pair.2) := by
  cases body with
  | nil => rfl
  | cons tag xs =>
    rw [Der.parseLax, laxContents, sequenceBytes]
    by_cases good : tag = 48
    · rw [ite_eq_left good, ite_eq_left good]
      cases Der.skipSequenceLength xs with
      | none => rfl
      | some rest =>
        dsimp only [Option.bind_eq_bind, Option.bind_some]
        cases Der.readInteger rest with
        | none => rfl
        | some pair =>
          obtain ⟨left, after⟩ := pair
          dsimp only [Option.bind_eq_bind, Option.bind_some]
          cases Der.readInteger after with
          | none => rfl
          | some pair =>
            obtain ⟨right, suffix⟩ := pair
            rfl
    rw [ite_eq_right good, ite_eq_right good]
    rfl

/-- A successful layout specifies the full payloads including
all of their individual leading zeros. -/
theorem laxContents_eq {x y : Nat} (pair : LaxFields body a b x y) :
    laxContents body = some (shortContent a x, shortContent b y) := by
  obtain ⟨seq, lr, ls, rest, skip, left, right, eq⟩ := pair.layout
  let remaining := [2] ++ ls ++ shortContent b y ++ rest
  have bytes : body = 0x30 :: (seq ++ ([2] ++ lr ++ shortContent a x ++ remaining)) := by
    rw [eq]
    simp only [remaining, List.append_assoc, List.cons_append, List.nil_append]
  rw [laxContents, bytes, sequenceBytes, ite_eq_left rfl, skip.skip]
  simp only [Option.bind_some, left.integer, Option.bind_eq_bind, remaining, right.integer]
  rfl

/-- The measured INTEGER cursor and width still point at the original
payload inside the bounded input. Empty payloads need no byte access. -/
def LaxContent (first : Bool) (m : Memory) (data : Word) (total : Nat)
    (a : List UInt8) (q : Nat → Word) : Prop :=
  ∃ off, off + a.length ≤ total ∧ FieldAt m (data + word off) a ∧
    q (scanStart first) = word off ∧ q (scanCount first) = word a.length

/-- A matched pair reaches the two field scans with measured offsets
and lengths. A syntax failure returns through the common epilogue. -/
def LaxDecision (base data : Word) (r : Nat → Word) (m : Memory)
    (total : Nat) (parsed : Option (List UInt8 × List UInt8)) (t : State) : Prop :=
  match parsed with
  | none => LaxFailure base r t
  | some (left, right) =>
    t.pc = base + 271 ∧ LaxSaved r t.regs ∧
      LaxContent true m data total left t.regs ∧ LaxContent false m data total right t.regs

end BtcLean.Impl.ISA.X86.Eval.PubKey
