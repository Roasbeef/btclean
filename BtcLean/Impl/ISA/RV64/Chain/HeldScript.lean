import BtcLean.Impl.ISA.RV64.Chain.NarrowScript
import BtcLean.Impl.ISA.RV64.Chain.OutsideCalls
import BtcLean.Impl.ISA.RV64.Chain.ScriptPlace
import BtcLean.Impl.ISA.RV64.Chain.Since

/-!
# Scripts in memory that the program uses

The script of a spent output lies in the coin cache, and Core builds the redeem
script on its stack. The program can write these bytes, so they survive a step
only because they are in use and the step changes other ranges.

Checked claims:

* `HeldScript.after`: the script survives steps that change other ranges.
* `HeldScript.seen`: a function whose stack is apart may read the script.
* `HeldScript.byte`: a load of one byte.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend (Data)
open Wide

variable {p : Permissions} {H : Heap (Data p)} {a s : Word} {bytes : List UInt8}
  {S : Word × Nat} {T gone : List (Word × Nat)} {k : Nat} {m heap : Memory}

/-- The script object at `a` with its bytes at `s`, all of them in use. -/
structure HeldScript (p : Permissions) (H : Heap (Data p)) (a : Word) (bytes : List UInt8)
    (s : Word) (m : Memory) : Prop where
  /-- The object can be read. -/
  object : Shown p.readable 8 (a, 32)
  /-- The object is in use. -/
  objectTaken : H.Owned m a 32
  /-- The bytes can be read. -/
  text : Shown p.readable 1 (s, bytes.length)
  /-- The bytes are in use. -/
  textTaken : H.Owned m s bytes.length
  /-- The size leaves room for the 29 that marks a block. -/
  small : bytes.length < 2 ^ 30
  /-- The bytes do not wrap around the address space. -/
  wrap : s.toNat + bytes.length < 2 ^ 64
  /-- The object leads to the bytes. -/
  place : ScriptPlaced a s bytes.length m
  /-- The contents. -/
  same : Spells s bytes m

/-- The script survives changes of other ranges. -/
theorem HeldScript.after (h : HeldScript p H a bytes s m) (step : Since H [] T k m heap)
    (one : ∀ q ∈ T, Apart q (a, 32)) (two : ∀ q ∈ T, Apart q (s, bytes.length)) :
    HeldScript p H a bytes s heap := by
  obtain ⟨object, objectTaken, text, textTaken, small, wrap, place, same⟩ := h
  have first := step.copy objectTaken one
  have second := step.copy textTaken two
  refine ⟨object, step.owned objectTaken, text, step.owned textTaken, small, wrap, ?_,
    fun i lt => (second i lt).trans (same i lt)⟩
  unfold ScriptPlaced at place ⊢
  have size : readLE heap (a + 28#64) 4 = readLE m (a + 28#64) 4 := by rv_fact
  have ptr : readLE heap a 8 = readLE m a 8 := by rv_fact
  rwa [size, ptr]

/-- A function whose stack is apart may read the script. -/
theorem HeldScript.seen (h : HeldScript p H a bytes s m) (one : Apart S (a, 32))
    (two : Apart S (s, bytes.length)) : SeenAt p S a bytes m :=
  script_seen h.object one (h.small.trans (by decide)) h.place h.text two h.wrap h.same

/-- One byte of the script. -/
theorem HeldScript.byte {a : Word} (h : HeldScript p H a bytes s m) {i : Nat}
    (lt : i < bytes.length) :
    readLE m (s + BitVec.ofNat 64 i) 1 = BitVec.ofNat 64 bytes[i].toNat := by
  rw [Btcd.RiscV.readByte]
  have := h.same i lt
  rw [word] at this
  rw [this]
  apply BitVec.eq_of_toNat_eq
  have := bytes[i].toNat_lt
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    UInt8.toNat_toBitVec]

end BtcLean.Impl.ISA.RV64.Chain
