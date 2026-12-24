import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterScriptSource

/-!
  # Reader memory for the two RV64 signing scans

  The two calls use the same references, nested scratch and
  null output. Only their return addresses differ.

  Checked claims:
  * The reader preserves the loop fields, offset and SHA state.
  * The return restores all registers in the signing cursor.
  * All four return links are aligned.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access readable writable executable imageIndex)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)
open Core.Legacy (transaction HeaderAt caller)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {s t u v w : State}
variable {body : TxBody} {i j : Nat} {bytes script signature : List UInt8}
  {entry : State}

open Core.Legacy (inputPrefix)
open BtcLean.Serialize
variable {tx : Tx} {coin : Coin} {input : TxIn}

open BtcLean.Impl.ISA.TokenizerImages
variable {code : List UInt8} {pos n : Nat} {second : Bool}
  {base ptr address array : Word} {key : List UInt8} {method : UInt8}


/-- The null-output reader uses a nested stack and two local references. -/
def scanArea : Core.Area := ⟨hashFrame + -112, hashFrame + 168, hashFrame + 156⟩

/-- Each call resumes at its own success test. Inline and external
scripts use separate call sites in both passes. -/
def scanLink (n : Nat) (second : Bool) : Word :=
  if n ≤ 28 then
    if second then coreRV64SignatureHashBase + 484 else coreRV64SignatureHashBase + 400
  else if second then coreRV64SignatureHashBase + 514 else coreRV64SignatureHashBase + 430

/-- All calls use the reached script end and the two actual references. -/
def ScanCall (base : Word) (second : Bool) (n : Nat) (r : Nat → Word) : Prop :=
  r 1 = scanLink n second ∧ r 2 = hashFrame ∧ r 10 = hashFrame + 168 ∧
  r 11 = scriptAt base n ∧ r 12 = hashFrame + 156 ∧ r 13 = 0

/-- Both sets of arguments describe the same writable locations. -/
theorem ScanCall.area (h : ScanCall base second n r) : GetOp.area r = scanArea := by
  rw [GetOp.area, h.2.1, h.2.2.1, h.2.2.2.2.1]
  rfl

/-- The indirect return preserves the actual return address. -/
theorem ScanCall.aligned (h : ScanCall base second n r) : r 1 &&& ~~~1 = r 1 := by
  rw [h.1]
  unfold scanLink
  cases second <;> split <;> decide

/-- Each of the three writable regions is separated from the others
and from the complete signing script. -/
theorem scanArea_fields (place : Place base n) :
    DisjointRead scanArea.sp 112 scanArea.iter 8 ∧ DisjointRead scanArea.sp 112 scanArea.dst 4 ∧
    Apart scanArea.iter scanArea.dst 4 ∧ scanArea.Clear 112 (scriptAt base 0) n :=
  ⟨away (by decide), away (by decide), away (by decide),
    place.apart (by decide), place.apart (by decide), place.apart (by decide)⟩

/-- The reader preserves the saved input offset and changes only
memory allowed by the signing cursor. -/
theorem scanChanges (keep : scanArea.Preserved 112 m heap) :
    InputChanges m heap ∧ readLE heap hashFrame 8 = readLE m hashFrame 8 ∧
      Framed m heap (hashFrame + -112) 288 := by
  refine ⟨?_, keep _ _ ⟨away (by decide), away (by decide), away (by decide)⟩, ?_⟩
  · intro a k low high
    exact keep _ _ ⟨low.storeField 224 112 (by decide),
      high.storeField 96 8 (by decide), high.storeField 84 4 (by decide)⟩
  intro a k gap
  exact keep _ _ ⟨gap.storeField 0 112 (by decide), gap.storeField 280 8 (by decide),
    gap.storeField 268 4 (by decide)⟩

/-- A returning reader restores every register required by the
signing loop, including the script start and separator count. -/
theorem scanKept (h : GetOp.Restored r q) : ParserKept r q := by
  obtain ⟨_, a, b, c, d, e, f, g, h, i, j, k, l, p, o, x⟩ := h
  intro idx member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl <;> assumption

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter
