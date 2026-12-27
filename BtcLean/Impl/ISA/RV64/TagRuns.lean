import BtcLean.Crypto.Secp256k1.TaggedHash
import BtcLean.Impl.ISA.RV64.GoEnter
import BtcLean.Impl.ISA.TagMessage
import BtcLean.Impl.ISA.TaprootImages
import BtcLean.Impl.ISA.X86.GoNew

/-!
  # What btcd's callers need to know about TaggedHash on RV64

  The Taproot code of btcd calls chainhash.TaggedHash for a list of one message.
  This module states what a caller provides and what every run does.

  Checked claims:
  * The facts stay valid for a caller with more inputs.
  * A linked text gives the premises about the tag.
-/

namespace BtcLean.Impl.ISA.RV64

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86 (New)

namespace TagHash

open BtcLean.Impl.ISA.TagHash (Message)

/-- The premises about the arguments of TaggedHash: the bytes of the tag are
inputs, and the list is aligned and has one message. Both slices have legal
capacities. -/
def Args (p : Permissions) (H : GoHeap) (a : StackArea) (I : Word → Prop) (start : Memory)
    (key input : List UInt8) (s : State) : Prop :=
  s.regs 11 = word key.length ∧ key.length < 2 ^ 32 ∧
    (key.length ≤ (s.regs 12).toNat ∧ (s.regs 12).toNat < 2 ^ 63) ∧
    Span (fun x => p.readable x ∧ I x) (s.regs 10) key.length ∧
    ShaReply.argument start (s.regs 10) (word key.length) = key ∧ s.regs 14 = 1 ∧
    ((s.regs 13).toNat % 8 = 0 ∧ (readLE s.mem (s.regs 13 + 16) 8).toNat < 2 ^ 63) ∧
    Message p H a s.mem (s.regs 13) input

/-- A linked text of the program is a tag. -/
theorem Args.of_text {p : Permissions} {H : GoHeap} {a : StackArea} {I : Word → Prop}
    {start : Memory} {key input : List UInt8} {s : State} {t : Word × Array (BitVec 8)} {n : Nat}
    (text : Constant p I start t) (name : t.2.toList.map UInt8.ofBitVec = key)
    (size : t.2.size = n) (few : n < 2 ^ 32) (at_ : s.regs 10 = t.1)
    (len : s.regs 11 = word n ∧ s.regs 12 = word n) (one : s.regs 14 = 1)
    (even : (s.regs 13).toNat % 8 = 0 ∧ (readLE s.mem (s.regs 13 + 16) 8).toNat < 2 ^ 63)
    (message : Message p H a s.mem (s.regs 13) input) : Args p H a I start key input s := by
  have long : key.length = n := by rw [← name, List.length_map, Array.length_toList, size]
  have small : (word n).toNat = n := Nat.mod_eq_of_lt (by omega)
  refine ⟨long ▸ len.1, long ▸ few, by rw [len.2, small, long]; omega, ?_, ?_, one, even, message⟩
  · rw [at_, long, ← size]
    exact ⟨text.1.1, fun i hi => ⟨text.1.2 i hi, text.2.1.2 i hi⟩⟩
  rw [at_, long, ← name]
  refine List.ext_getElem (by simp [ShaReply.argument, small, size]) fun i lt _ => ?_
  have lt : i < t.2.size := by simpa [ShaReply.argument, small, size] using lt
  simp only [ShaReply.argument, List.getElem_ofFn, List.getElem_map, Array.getElem_toList]
  exact congrArg UInt8.ofBitVec ((text.2.2 i lt).trans (getElem!_pos t.2 i lt))

end TagHash

/-- Every run of TaggedHash returns the tagged hash of the message in a new
object. A run may use `depth` bytes of stack and takes at most `fee` from the
heap. The inputs of the caller contain `K` with the values of `code`. -/
def TagRuns (p : Permissions) (lib : Library) (H : GoHeap) (depth most fee : Nat)
    (K : Word → Prop) (code : Memory) : Prop :=
  ∀ (I : Word → Prop) (start : Memory) (tag : String) (input : List UInt8) (s : State),
    (∀ x, K x → I x) → (∀ x, K x → start x = code x) →
    GoEnter p H depth 56 btcdRV64TaggedHashBase btcdRV64TaggedHash I start s →
    TagHash.Args p H ⟨s.regs 2, depth, 56⟩ I start tag.toUTF8.toList input s →
    input.length ≤ most → fee ≤ H.room s.mem →
    Served p lib (fun t => Back s t ∧ New p H (t.regs 10) 32 s.mem t.mem ∧
      ShaReply.argument t.mem (t.regs 10) 32 = Secp256k1.taggedHash tag input ∧
      GoEffect p writerAssert H (s.regs 2) [(s.regs 2 + 8, 48)] fee s.mem t.mem) s

/-- The facts for a caller with more inputs. -/
theorem TagRuns.widen {p : Permissions} {lib : Library} {H : GoHeap} {depth most fee : Nat}
    {I K : Word → Prop} {code m : Memory} (h : TagRuns p lib H depth most fee K code)
    (sub : ∀ x, K x → I x) (same : ∀ x, K x → m x = code x) :
    TagRuns p lib H depth most fee I m :=
  fun J start tag input s sub' same' => h J start tag input s (fun x mem => sub' x (sub x mem))
    fun x mem => (same' x (sub x mem)).trans (same x mem)

end BtcLean.Impl.ISA.RV64
