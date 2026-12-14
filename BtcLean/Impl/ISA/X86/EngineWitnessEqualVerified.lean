import BtcLean.Impl.ISA.X86.EngineWitnessVerifyResult

/-!
  # The selected x86-64 EQUALVERIFY result

  Checked claims:
  * The original signature and public key remain after the two
    checked verification returns, for both equality outcomes.
  * The dispatcher receives nil or the actual copied error
    interface for every admitted runtime scratch choice.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment old live window separate outside initial)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

open BtcLean.Impl.ISA.RV64.NewEngine (Loaded SliceAt)

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {v out : State} {m : Memory}

open BtcLean.Impl.Btcd.RiscV (storeLE readLE_store64)
open BtcLean.Impl.ISA.Scan (Framed)


variable {u s t y : State} {left right : Memory}

/-- The received interface, both original stack items and selected
input data survive to the dispatcher's actual return site. -/
structure VerifiedEqual (m : Memory) (sig h : List UInt8) (signature key : Script.Token)
    (u y : State) (left right : Memory) : Prop where
  /-- The returned pair follows the actual decision. -/
  result : VerifyResult left right h key u y
  /-- The original loaded bytes remain available. -/
  kept : Core.Heap.Preserved live old 296 m y.mem
  /-- Two entries remain on the main stack. -/
  main : SliceAt y.mem (window 0 + 288) (window 2) 2 1003
  /-- The lower entry contains the original signature. -/
  first : PushItem permissions y.mem (window 2) 0xc000 sig.length 0 sig.length 0 signature
  /-- The top entry contains the original public key. -/
  second : PushItem permissions y.mem (window 2) 0xc000 sig.length signature.byteSize sig.length
    1 key

/-- Neither runtime response disturbs the real unlocking payloads,
their headers or the caller's depth-two stack. -/
theorem TestedEqual.finish (test : TestedEqual m sig h signature key s t v u)
    (done : VerifyResult left right h key u y)
    (src : ParseInput permissions live m old 0x6000 0xc000 (word sig.length) sig) :
    VerifiedEqual m sig h signature key u y left right := by
  have writes := done.writes
  have kept : Core.Heap.Preserved live old 296 m y.mem :=
    fun a n held gap => (writes.kept a n held gap).trans (test.kept a n held gap)
  have raw : (word sig.length).toNat = sig.length := by
    have bound := lt_of_le_of_lt src.fits src.limit
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have preserve {j pos : Nat} {token : Script.Token} (bound : j < 2)
      (item : PushItem permissions u.mem (window 2) 0xc000 sig.length pos sig.length j token) :
      PushItem permissions y.mem (window 2) 0xc000 sig.length pos sig.length j token := by
    have frame : DisjointRead 0x7000 verifySpan (window 2) 48 :=
      separate (by decide) (by decide) (by decide)
    have obj : DisjointRead (window 5) 24 (window 2) 48 :=
      separate (by decide) (by decide) (by decide)
    have msg : DisjointRead (window 6) 21 (window 2) 48 :=
      separate (by decide) (by decide) (by decide)
    have extend := fun h => PushItem.keep (token := token) (pos := pos) (d := j) h src
      test.kept kept (fun off n _ => writes _ _ (frame.field off n (by omega))
        (obj.field off n (by omega)) (msg.field off n (by omega)))
    rw [raw] at extend
    exact extend item
  refine ⟨done, kept, ⟨Eq.trans ?_ test.main.1, Eq.trans ?_ test.main.2.1,
    Eq.trans ?_ test.main.2.2⟩, preserve (by decide) test.first, preserve (by decide) test.second⟩
  all_goals apply writes
  all_goals exact separate (by decide) (by decide) (by decide)

/-- The two verification services have independently chosen private
stacks after the linked caller has obtained the measured Boolean. -/
def EqualVerified (i count : Nat) (sig h : List UInt8) (signature key : Script.Token) : Prop :=
  let m := DigestLayout.memory i count sig (Script.payToPubKeyHashScript h)
  EqualThrough i count sig h signature key fun u =>
    ∀ left right : Memory, ∃ y, VerifiedEqual m sig h signature key u y left right

/-- The selected bytes determine the nil or typed error return
at dispatch +1541 with both input slices intact. -/
theorem equalVerified (valid : i < count) (fit : count ≤ 2 ^ 21)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20) :
    EqualVerified i count sig h signature key := by
  have small := unlock.pairLength.trans (by decide : 1050 ≤ 10000)
  have ok := DigestLayout.ordered valid fit small ((keyHashLength size).le.trans (by decide))
  have src := Split.parsed (data := 0xc000) (by decide) (by decide)
    (SplitFixture.unlocking ok) unlock.parses small
  apply EqualThrough.continueWith (equalDecision valid fit unlock size)
  intro _ s t v u m _ test branch left right
  obtain ⟨y, done⟩ := test.resume branch (equalCode ok) (verifyFields ok)
    (DigestLayout.dropCode ok) left right
  exact ⟨y, test.finish done src⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
