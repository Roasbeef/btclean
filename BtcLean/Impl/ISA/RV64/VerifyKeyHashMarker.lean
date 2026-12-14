import BtcLean.Impl.ISA.RV64.VerifyKeyHashBuilderSave
import BtcLean.Impl.ISA.Spend.SignaturePush

/-!
  # The first byte of the RV64 signature push

  The three encoding paths calculate a cursor into the empty inline
  script and pass one byte by reference to the same insertion routine.

  Checked claims:
  * The local byte is the head of the independent signature encoding.
  * All three branches reach the linked insertion with the selected byte.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open Verify (child)
open VerifyWitness (sp away)
open VerifySequencePool (permissions)
open VerifySequenceFixture (readable writable access)
open Tokenizer (word)

set_option maxRecDepth 65536

variable {r : Nat → Word} {m : Memory}

open VerifySequenceFixture (kept live)
open Core.SequencePool (reader)

variable {sig hash signature key : List UInt8} {ptr address array fresh : Word}
  {x z v w u y t : State} {one two three : Memory}
open Eval.Dup (LoopRegs)
open BtcLean.Impl.ISA.TokenizerImages

variable {s a b c out : State} {fourth : Memory}

open Core.SequencePool (headers payload)
open VerifySequencePool (respond)
open BtcLean.Impl.ISA.SpendImages
open Scan (Framed)
open Eval.Payload.Sequence (protectSpan)
open Core.StackItems (regionSpan)

open Eval.Payload.Sequence (protect retain retainedSpan Store Registers)
open Core.StackItems (prior)
open Eval.Payload (Kept)
open Eval.Payload.Sequence (during duringSpan)
open VerifySequenceFixture (imageIndex executable ordered)
open EngineWitness (Segment)
open Core.StackItems (Items)
open Tokenizer (Keeps)

/-- The length selects a distinct stack byte and return site for the
first insertion. The two wider cases still need their length bytes. -/
def byWidth {α : Type} (n : Nat) (short medium large : α) : α :=
  if n ≤ 75 then short else if n ≤ 255 then medium else large

/-- The first insertion reads a single byte from this local address. -/
def markerSlot (n : Nat) : Word := builderFrame + byWidth n 27 28 30

/-- The direct branch writes the count. The other branches write the
PUSHDATA1 or PUSHDATA2 marker. -/
def markerWord (n : Nat) : Word := byWidth n (word n) 76 77

/-- The link identifies the first instruction following each insertion. -/
def markerLink (n : Nat) : Word :=
  coreRV64BuildSignatureScriptBase + byWidth n 82 250 380

/-- The first insertion appends one stack byte to the empty adjacent script. -/
def MarkArgs (r : Nat → Word) (array : Word) (m : Memory) (n : Nat) (t : State) : Prop :=
  t.pc = coreRV64PrevectorInsertBase ∧ t.regs 1 = markerLink n ∧
  BuildLive r array t.regs ∧ t.regs 10 = checkFrame + 88 ∧ t.regs 11 = checkFrame + 88 ∧
  t.regs 12 = markerSlot n ∧ t.mem = storeLE 1 m (markerSlot n) (markerWord n)

/-- The first byte placed by the builder is the head of the canonical
push of the entire signature, even for a non-minimal unlocking push. -/
theorem MarkArgs.head (h : MarkArgs r array m signature.length t)
    (size : signature.length ≤ 520) :
    (Script.pushEncoding signature).head? = some (UInt8.ofBitVec (t.mem (t.regs 12))) := by
  rw [Spend.signaturePush size, Spend.signatureHeader_eq size,
    h.2.2.2.2.2.1, h.2.2.2.2.2.2]
  simp only [storeLE, BitVec.sub_self, BitVec.toNat_zero, Nat.zero_lt_succ, ↓reduceIte,
    Nat.mul_zero, BitVec.ushiftRight_zero, markerWord, byWidth]
  split_ifs <;> try rfl
  rw [word, BitVec.truncate, BitVec.setWidth_ofNat_of_le (by decide)]
  rfl

variable {q : Nat → Word} {n : Nat}

-- The three decoded stores expose the same call, cursor and preserved registers.
local macro "finishMarker " q:ident keep:ident dst:ident zero:ident
    sel:ident : tactic =>
  `(tactic|
    (have liveAt := $keep
     refine ⟨_, .refl, rfl, ?_, ⟨liveAt.1, liveAt.2.1, liveAt.2.2.1, liveAt.2.2.2.1, ?_⟩,
       liveAt.2.2.1, ?_, ?_, ?_⟩
     · rw [markerLink, ($sel)]
       rfl
     · intro j hj
       have same := liveAt.2.2.2.2 j hj
       simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
       rcases hj with h | h | h | h | h | h <;> subst j <;> exact same
     · change $q 10 + ($q 14 <<< 32 >>> 32) = _
       rw [($dst), ($zero)]
       rfl
     · rw [markerSlot, ($sel)]
       rfl
     · rw [markerSlot, markerWord, ($sel), ($sel)]))

private theorem shortMarker
    (mapped : Text.Mapped coreRV64BuildSignatureScriptBase coreRV64BuildSignatureScript m)
    (ex : TextAccess permissions coreRV64BuildSignatureScriptBase coreRV64BuildSignatureScript.size)
    (keep : BuildLive r array q) (dst : q 10 = checkFrame + 88) (zero : q 14 = 0)
    (count : q 15 = word n) (le : n ≤ 75) :
    CheckedArrives permissions ⟨coreRV64BuildSignatureScriptBase + 56, q, m⟩
      (MarkArgs r array m n) := by
  rv_window mapped ex
  rw [zero, ite_eq_left (by decide)]
  rv_window mapped ex
  rv_window mapped ex
  have top := keep.1
  rv_stores mapped ex as saved with [top]
  have width (a b c : Word) : byWidth n a b c = a := ite_eq_left le
  rw [count]
  finishMarker q keep dst zero width

private theorem longerMarker
    (mapped : Text.Mapped coreRV64BuildSignatureScriptBase coreRV64BuildSignatureScript m)
    (ex : TextAccess permissions coreRV64BuildSignatureScriptBase coreRV64BuildSignatureScript.size)
    (keep : BuildLive r array q) (dst : q 10 = checkFrame + 88) (zero : q 14 = 0)
    (count : q 15 = word n) (lo : ¬ n ≤ 75) (size : n ≤ 520) :
    CheckedArrives permissions ⟨coreRV64BuildSignatureScriptBase + 214, q, m⟩
      (MarkArgs r array m n) := by
  have length : (q 15).toNat = n := by
    rw [count, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have top := keep.1
  rv_window mapped ex
  rw [length]
  by_cases mid : n ≤ 255
  · rw [ite_eq_right (by change ¬ decide (255 < n) = true; simp [mid])]
    rv_window mapped ex
    rw [zero, ite_eq_left (by decide)]
    rv_window mapped ex
    rv_window mapped ex
    rv_stores mapped ex as saved with [top]
    have width (a b c : Word) : byWidth n a b c = b := by simp [byWidth, lo, mid]
    finishMarker q keep dst zero width
  rw [ite_eq_left (by change decide (255 < n) = true; simp; omega)]
  rv_window mapped ex
  rw [length, ite_eq_right (by change ¬ decide (65536 ≤ n) = true; simp; omega)]
  rv_window mapped ex
  rw [zero, ite_eq_right (by decide)]
  rv_window mapped ex
  rv_stores mapped ex as saved with [top]
  have width (a b c : Word) : byWidth n a b c = c := by simp [byWidth, lo, mid]
  finishMarker q keep dst zero width

/-- The length branch and first insertion agree on the marker address,
the continuation and the byte passed by reference for every legal length. -/
theorem placeMarker
    (mapped : Text.Mapped coreRV64BuildSignatureScriptBase coreRV64BuildSignatureScript m)
    (ex : TextAccess permissions coreRV64BuildSignatureScriptBase coreRV64BuildSignatureScript.size)
    (keep : BuildLive r array q) (dst : q 10 = checkFrame + 88) (zero : q 14 = 0)
    (count : q 15 = word n) (size : n ≤ 520) :
    CheckedArrives permissions ⟨markPC n, q, m⟩ (MarkArgs r array m n) := by
  by_cases small : n ≤ 75
  · rw [markPC, ite_eq_right (by omega)]
    exact shortMarker mapped ex keep dst zero count small
  rw [markPC, ite_eq_left (by omega)]
  exact longerMarker mapped ex keep dst zero count small size

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
