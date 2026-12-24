import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterSelectedWitness
import BtcLean.Impl.ISA.RV64.VerifyScriptStored
import BtcLean.Impl.ISA.Spend.KeyHashTokens

/-!
  # The signed script code in the RV64 loop

  CHECKSIG has already removed any matching signature pushes.
  The first signing pass and the payload pass both see this same
  object. A script of at most 28 bytes lies inside it and a longer
  one lies in a heap buffer behind its pointer.

  Checked claims:
  * The caller supplies the exact script after signature removal.
  * Prior signing writes preserve the size, the pointer and every byte.
  * The P2PKH script code occupies either four or twenty-five bytes inline.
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
variable {body : TxBody} {i j : Nat} {bytes script hash signature : List UInt8}
  {entry : State}

open Core.Legacy (inputPrefix)
open BtcLean.Serialize
variable {tx : Tx} {coin : Coin} {input : TxIn}

open BtcLean.Impl.ISA.TokenizerImages
variable {code : List UInt8} {pos n k : Nat} {second : Bool}
  {base ptr address array : Word} {key : List UInt8} {method : UInt8}

/-- A short script lies inside the object. A long one lies in the heap
above every address that the signing routine writes. -/
def Place (base : Word) (n : Nat) : Prop :=
  (n ≤ 28 ∧ base = checkFrame + 56) ∨
    (28 < n ∧ n ≤ 10000 ∧ 0x4700000 ≤ base.toNat ∧ base.toNat + n ≤ 0x4900000)

/-- The object's size field and its pointer describe a script at this address. -/
def Held (base : Word) (n : Nat) (m : Memory) : Prop :=
  Place base n ∧ readLE m (checkFrame + 84) 4 = word (codeCount n) ∧
    (28 < n → readLE m (checkFrame + 56) 8 = base)

/-- The address of one offset in the script. -/
def scriptAt (base : Word) (pos : Nat) : Word := base + word pos

/-- Consecutive offsets add. -/
theorem scriptAt_add (base : Word) (i n : Nat) :
    scriptAt base (i + n) = scriptAt base i + word n := by
  rw [scriptAt, scriptAt, BitVec.add_assoc]
  congr 1
  exact BitVec.ofNat_add ..

/-- The two locations bound the script by the interpreter's limit. -/
theorem Place.bound (h : Place base n) : n ≤ 10000 := by
  unfold Place at h
  omega

/-- No offset within the script wraps. -/
theorem Place.toNat (h : Place base n) (fit : pos ≤ n) :
    (scriptAt base pos).toNat = base.toNat + pos ∧
      (base.toNat = 30120 ∧ n ≤ 28 ∨ 0x4700000 ≤ base.toNat ∧ base.toNat + n ≤ 0x4900000) := by
  have limit := h.bound
  have loc : base.toNat = 30120 ∧ n ≤ 28 ∨
      0x4700000 ≤ base.toNat ∧ base.toNat + n ≤ 0x4900000 := by
    rcases h with ⟨inline, rfl⟩ | ⟨_, _, lo, hi⟩
    · exact .inl ⟨rfl, inline⟩
    exact .inr ⟨lo, hi⟩
  refine ⟨?_, loc⟩
  rw [scriptAt, BitVec.toNat_add, word, BitVec.toNat_ofNat]
  omega

/-- Every part of the script is readable. -/
theorem Place.readable (h : Place base n) (fit : pos + k ≤ n) :
    Span permissions.readable (scriptAt base pos) k := by
  obtain ⟨start, loc⟩ := h.toNat (pos := pos) (by omega)
  rcases loc with _ | _
  · exact VerifySequenceFixture.readable (by omega)
  exact (poolSpan (by omega)).mono fun _ h => h.1

/-- Every write region of the signing routine misses the whole script. -/
theorem Place.apart {p : Word} (h : Place base n)
    (low : p.toNat + k ≤ 30120) : DisjointRead p k (scriptAt base 0) n := by
  obtain ⟨start, loc⟩ := h.toNat (Nat.zero_le n)
  exact away (by omega)

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The source connects the signing frame's original argument with
the script object, its checked extent and the linked image. -/
structure ScriptSource (script code : List UInt8) (base : Word) (entry : State) : Prop where
  /-- The interpreter's limit applies to the executed program. -/
  size : script.length ≤ 10000
  /-- The script code contains at least the signature opcode. -/
  pos : 0 < code.length
  /-- Each complete token differs from the separator opcode. -/
  tokens : Spend.SeparatorFree code 0
  /-- The hash call receives the actual script object. -/
  ptr : entry.regs 11 = checkFrame + 56
  /-- The selected checker supplies the linked text and data. -/
  image : ScriptImage script entry.mem
  /-- The process guard is present before the first scan. -/
  guard : readLE entry.mem 0x6028 8 = 0xc0ffee
  /-- The object carries the exact code size and any external address. -/
  held : Held base code.length entry.mem
  /-- The full script occupies the storage selected by its size. -/
  contents : Core.ScriptRange entry.mem (scriptAt base 0) (scriptAt base code.length) code

/-- The reached CHECKSIG call supplies the script produced by
signature removal, including the case where the push is deleted. -/
theorem scriptSource (h : AtSignatureHash hash signature key ptr address array r q method s entry)
    (size : hash.length = 20) :
    ScriptSource (keyHashScript hash) (Spend.keyHashCode hash signature) (checkFrame + 56)
      entry := by
  have bound : 0 < (Spend.keyHashCode hash signature).length ∧
      (Spend.keyHashCode hash signature).length ≤ 28 := by
    rw [Spend.keyHashCode_length size]
    split <;> decide
  refine ⟨keyHashSmall size, bound.1, Spend.keyHashCode_tokens size, h.args.2.2.2.1,
    h.memory.inputs.image, h.memory.inputs.guard, ⟨.inl ⟨bound.2, rfl⟩, ?_, by omega⟩,
    h.memory.inputs.code⟩
  rw [codeCount, ite_eq_left bound.2]
  exact h.memory.inputs.length

/-- No previous signing write changes the object or any
byte of the suffix still to be parsed. -/
theorem ScriptSource.ready (source : ScriptSource script code base entry)
    (writes : PubWrites entry.mem m) (fit : pos ≤ code.length) :
    Held base code.length m ∧
    Core.ScriptRange m (scriptAt base pos) (scriptAt base code.length) (code.drop pos) := by
  have live : Core.ScriptRange m (scriptAt base 0) (scriptAt base code.length) code :=
    source.contents.after fun _ lt =>
      Framed.byte writes (source.held.1.apart (by decide)) lt
  have rest := live.drop fit
  rw [← scriptAt_add, Nat.zero_add] at rest
  exact ⟨⟨source.held.1, (writes _ _ (away (by decide))).trans source.held.2.1,
    fun long => (writes _ _ (away (by decide))).trans (source.held.2.2 long)⟩, rest⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter
