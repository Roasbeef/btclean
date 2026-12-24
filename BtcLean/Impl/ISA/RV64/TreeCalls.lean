import BtcLean.Impl.ISA.RV64.BufferCalls
import BtcLean.Impl.ISA.SliceArg
import BtcLean.Impl.ISA.TapTag

/-!
  # The calls of btcd's Taproot commitment check on RV64

  The commitment check hashes a tree with chainhash.TaggedHash. It collects two
  nodes in a new slice and compares them with bytealg.Compare. The curve
  arithmetic of the key tweak is in taprootOutputKeyFromTweak. At the end the
  check compares its error with two known errors. The code of these functions
  stays outside the proof. This module states what each call needs and what it
  returns.

  Checked claims:
  * The contract names the exact registers, ranges and results of each call.
-/

namespace BtcLean.Impl.ISA.RV64

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Taproot (TapTag tweaked)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- What the registers and the stack at `sp` say about a tweaked key: the
parity in the low byte of register 10, the error in register 11 and the key
`off` bytes above `sp`. -/
def TweakReply (off : Nat) (key : Option (Bool × List UInt8)) (sp : Word) (t : State) : Prop :=
  (key = none → t.regs 11 ≠ 0) ∧
    ∀ odd out, key = some (odd, out) → t.regs 11 = 0 ∧
      t.regs 10 &&& 0xff = (if odd then 1 else 0) ∧
      ShaReply.argument t.mem (sp + word off) 32 = out

/-- The library serves the calls. Each call may use `depth` bytes of stack and
takes at most `fee` from the heap. No message has more than `most` bytes. -/
structure TreeCalls (p : Permissions) (lib : Library) (H : GoHeap) (depth most fee : Nat) :
    Prop where
  /-- TaggedHash returns a pointer to the tagged hash of the only message in a
  list of slices. -/
  tagged : ∀ (k : TapTag) (I : Word → Prop) (start : Memory) (input : List UInt8) (s : State),
    GoEnter p H depth 56 btcdRV64TaggedHashBase btcdRV64TaggedHash I start s →
    s.regs 10 = k.rv64.2.1 → s.regs 11 = word k.size → s.regs 12 = word k.size →
    Mapped k.rv64.2.1 k.rv64.2.2 s.mem →
    s.regs 14 = 1 → s.regs 15 = 1 → (s.regs 13).toNat % 8 = 0 →
    Source p H ⟨s.regs 2, depth, 56⟩ s.mem (s.regs 13) 24 →
    readLE s.mem (s.regs 13 + 8) 8 = word input.length →
    input.length ≤ (readLE s.mem (s.regs 13 + 16) 8).toNat →
    Source p H ⟨s.regs 2, depth, 56⟩ s.mem (readLE s.mem (s.regs 13) 8) input.length →
    ShaReply.argument s.mem (readLE s.mem (s.regs 13) 8) (word input.length) = input →
    input.length ≤ most → fee ≤ H.room s.mem →
    Answers lib s fun t => Back s t ∧ Span p.readable (t.regs 10) 32 ∧
      Span p.writable (t.regs 10) 32 ∧
      (∀ i, i < 32 → ¬H.live s.mem (t.regs 10 + word i)) ∧
      (∀ i, i < 32 → H.live t.mem (t.regs 10 + word i)) ∧
      ShaReply.argument t.mem (t.regs 10) 32 = Secp256k1.taggedHash k.name input ∧
      GoEffect p writerAssert H (s.regs 2) [(s.regs 2 + 8, 48)] fee s.mem t.mem
  /-- The runtime makes an empty slice of bytes with a given capacity. -/
  make : ∀ (I : Word → Prop) (start : Memory) (n : Nat) (s : State),
    GoEnter p H depth 32 btcdRV64MakeSliceBase btcdRV64MakeSlice I start s →
    s.regs 10 = btcdRV64ByteTypeBase → Mapped btcdRV64ByteTypeBase btcdRV64ByteType s.mem →
    s.regs 11 = 0 → s.regs 12 = word n → n ≤ most → H.charge n ≤ H.room s.mem →
    Answers lib s fun t => Back s t ∧ Span p.readable (t.regs 10) n ∧
      Span p.writable (t.regs 10) n ∧ (∀ i, i < n → ¬H.live s.mem (t.regs 10 + word i)) ∧
      (∀ i, i < n → H.live t.mem (t.regs 10 + word i)) ∧
      GoEffect p writerAssert H (s.regs 2) [(s.regs 2 + 8, 24)] (H.charge n) s.mem t.mem
  /-- Compare returns a positive number exactly if the first slice is larger. -/
  compare : ∀ (I : Word → Prop) (start : Memory) (a b : List UInt8) (s : State),
    GoEnter p H depth 8 btcdRV64BytesCompareBase btcdRV64BytesCompare I start s →
    SliceArg p H ⟨s.regs 2, depth, 8⟩ s.mem (s.regs 10) (s.regs 11) (s.regs 12) a →
    SliceArg p H ⟨s.regs 2, depth, 8⟩ s.mem (s.regs 13) (s.regs 14) (s.regs 15) b →
    a.length ≤ most → b.length ≤ most →
    Answers lib s fun t => Back s t ∧
      (0 < (t.regs 10).toInt ↔ Script.Taproot.bytesLe a b = false) ∧
      GoEffect p writerAssert H (s.regs 2) [] 0 s.mem t.mem
  /-- taprootOutputKeyFromTweak tweaks a key by a hash on the stack. It returns
  an error exactly if there is no tweaked key. -/
  tweak : ∀ (I : Word → Prop) (start : Memory) (key hash : List UInt8) (s : State),
    GoEnter p H depth 96 btcdRV64TaprootOutputKeyFromTweakBase btcdRV64TaprootOutputKeyFromTweak I
      start s →
    SliceArg p H ⟨s.regs 2, depth, 96⟩ s.mem (s.regs 10) (s.regs 11) (s.regs 12) key →
    ShaReply.argument s.mem (s.regs 2 + 8) 32 = hash →
    key.length ≤ most → (key.length = 32 → s.regs 10 ≠ 0) → fee ≤ H.room s.mem →
    Answers lib s fun t => Back s t ∧ TweakReply 40 (tweaked key hash) (s.regs 2) t ∧
      GoEffect p writerAssert H (s.regs 2) [(s.regs 2 + 8, 88)] fee s.mem t.mem
  /-- The comparison of two errors that both came from errors.New compares the
  two pointers. -/
  errors : ∀ (I : Word → Prop) (start : Memory) (s : State),
    GoEnter p H depth 32 btcdRV64InterfaceEqualBase btcdRV64InterfaceEqual I start s →
    Mapped btcdRV64ErrTweakRangeBase btcdRV64ErrTweakRange s.mem →
    s.regs 10 = readLE s.mem btcdRV64ErrTweakRangeBase 8 →
    Answers lib s fun t => Back s t ∧
      t.regs 10 &&& 0xff = (if s.regs 11 = s.regs 12 then 1 else 0) ∧
      GoEffect p writerAssert H (s.regs 2) [(s.regs 2 + 8, 24)] 0 s.mem t.mem

end BtcLean.Impl.ISA.RV64
