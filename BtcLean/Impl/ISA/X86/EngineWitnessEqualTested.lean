import BtcLean.Impl.ISA.X86.EngineWitnessVerifySaved

/-!
  # Consuming the actual equality result on x86-64

  Checked claims:
  * Both branches of PopBool reach abstractVerify with the
    digest comparison in AL and a nil error.
  * The two unlocking entries are still backed by their original
    script bytes, with stack depth two.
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


variable {s t u : State}

/-- The tested bit comes from this execution's stack push. All
wrapper links and both unlocking slices are still available. -/
structure TestedEqual (m : Memory) (sig h : List UInt8) (signature key : Script.Token)
    (s t v u : State) : Prop where
  /-- The inner handler placed the Boolean and returned. -/
  result : EqualityResult m sig h signature key s t v
  /-- The checked pop returns the digest equality at the decision site. -/
  bit : CheckedBit (decide (Hash160.hash160 key.data = h)) v u
  /-- The caller and its parent retain their original saved words. -/
  saved : VerifySaved u.mem
  /-- The protected input bytes have not changed. -/
  kept : Core.Heap.Preserved live old 296 m u.mem
  /-- The main stack contains exactly two live items. -/
  main : SliceAt u.mem (window 0 + 288) (window 2) 2 1003
  /-- The first item contains the original signature bytes. -/
  first : PushItem permissions u.mem (window 2) 0xc000 sig.length 0 sig.length 0 signature
  /-- The second item contains the original public key bytes. -/
  second : PushItem permissions u.mem (window 2) 0xc000 sig.length signature.byteSize sig.length
    1 key

/-- The actual Boolean slice at depth three determines the returned
byte. The proof uses the same engine through both calls. -/
theorem EqualityResult.testIn {pk : List UInt8}
    (done : EqualityResult m sig h signature key s t v)
    (ok : Segment.Installed m (DigestLayout.parts i count sig pk))
    (src : ParseInput permissions live m
      old 0x6000 0xc000 (word sig.length) sig) :
    ∃ out, TestedEqual m sig h signature key s t v out := by
  obtain ⟨_, ⟨_, _, _, _, back⟩, stack, links⟩ := id done
  have image := DigestLayout.parserIn ok
  have guard : readLE v.mem (0x6000 + 16) 8 = 0x7000 :=
    (stack.kept _ _ image.guard image.apart).trans (ok.readField (i := 6) rfl)
  have pop := (DigestLayout.codeIn (a := btcdAMD64PopBoolBase) (bytes := btcdAMD64PopBool)
    ok 38 rfl (by decide +kernel)).after stack.kept
  obtain ⟨_, check⟩ := back.check links ((equalCodeIn ok).after stack.kept) guard
  obtain ⟨_, call, edge⟩ := check.nip pop guard
  obtain ⟨_, removed⟩ := check.remove call edge
    ((DigestLayout.codeIn ok 39 rfl (by decide +kernel)).after stack.kept) guard stack
  obtain ⟨out, bit⟩ := removed.scan pop stack.one
  obtain ⟨kept, main, first, second⟩ := bit.stack stack src
  exact ⟨out, done, bit, bit.saved links, kept, main, first, second⟩

/-- The original loader supplies the same reads on zero-filled memory. -/
theorem EqualityResult.test {pk : List UInt8}
    (done : EqualityResult (DigestLayout.memory i count sig pk) sig h signature key s t v)
    (ok : Segment.ordered 0 (DigestLayout.parts i count sig pk) = true)
    (src : ParseInput permissions live (DigestLayout.memory i count sig pk)
      old 0x6000 0xc000 (word sig.length) sig) :
    ∃ out, TestedEqual (DigestLayout.memory i count sig pk) sig h signature key s t v out :=
  EqualityResult.testIn done (.stock ok) src

/-- The two-script execution consumes its own comparison bit at
the linked abstractVerify decision. -/
def EqualTested (i count : Nat) (sig h : List UInt8) (signature key : Script.Token) : Prop :=
  let m := DigestLayout.memory i count sig (Script.payToPubKeyHashScript h)
  EqualReady i count sig h signature key fun _ z =>
    ∃ s t v u, EqualCall m sig h signature key z s ∧ TestedEqual m sig h signature key s t v u

/-- The committed hash and the original public key's digest
determine the verified Boolean for all admitted service replies. -/
theorem equalTested (valid : i < count) (fit : count ≤ 2 ^ 21)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20) :
    EqualTested i count sig h signature key := by
  have small := unlock.pairLength.trans (by decide : 1050 ≤ 10000)
  have short := (keyHashLength size).le.trans (by decide : 25 ≤ 10000)
  have ok := DigestLayout.ordered valid fit small short
  have src := Split.parsed (data := 0xc000) (by decide) (by decide)
    (SplitFixture.unlocking ok) unlock.parses small
  apply HashThrough.continueWith (equalPlaced valid fit unlock size)
  rintro _ _ _ _ ⟨origin, t, v, out, z, back, kept, path, ready, items,
    pushed, trace, again, operands, code, s, result, last, call, done⟩
  obtain ⟨u, tested⟩ := done.test ok src
  exact ⟨origin, t, v, out, z, back, kept, path, ready, items, pushed, trace, again,
    operands, code, s, result, last, u, call, tested⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
