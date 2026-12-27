import BtcLean.Impl.ISA.FrameQuad
import BtcLean.Impl.ISA.GoSource
import BtcLean.Impl.ISA.RV64.SigCacheTools

/-!
  # The hash and the entry in the frames of btcd's signature cache on RV64

  Exists and Add get the signature hash in the argument slots of their callers
  and hand its address to the map. Add also builds the new entry in its frame.

  Checked claims:
  * Four known words that were copied from the hash hold its bytes.
  * The arguments of a method are bytes that the map may rely on.
-/

namespace BtcLean.Impl.ISA.RV64.SigCache

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.Taproot (quad words)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {H : GoHeap} {I : Word → Prop} {start m heap : Memory}
  {hash bytes : List UInt8} {sp g : Word} {depth n : Nat}

/-- The bytes of a slice are stored at its address. -/
theorem stored_slice {b c : Word} (value : ShaReply.argument m b c = bytes) : Stored b bytes m := by
  intro i hi
  subst value
  simp [ShaReply.argument]

/-- Stored bytes are the bytes of a slice. -/
theorem slice_stored {b : Word} (value : Stored b bytes m) (small : bytes.length < 2 ^ 64) :
    ShaReply.argument m b (word bytes.length) = bytes := by
  have size : (word bytes.length).toNat = bytes.length := by
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
  refine List.ext_getElem (by simp [ShaReply.argument, size]) fun i _ hi => ?_
  simp only [ShaReply.argument, List.getElem_ofFn]
  exact congrArg UInt8.ofBitVec (value i hi)

/-- Known words of the frame that were copied from the hash hold its bytes. -/
theorem stored_quad {o : Nat} {l : Fields} (holds : Segwit.Holds heap sp l)
    (sub : ∀ q ∈ quad o (words m (sp + word o)), q ∈ l) (size : hash.length = 32)
    (value : Stored (sp + word o) hash m) : Stored (sp + word o) hash heap := by
  have same := Taproot.quad_words (sp := sp) (m := heap) fun f mem => holds f (sub f mem)
  have eq : ShaReply.argument heap (sp + word o) 32 = ShaReply.argument m (sp + word o) 32 :=
    Taproot.argument_words same
  intro i hi
  have wide (q : Memory) : (ShaReply.argument q (sp + word o) 32).length = 32 := by
    simp [ShaReply.argument]
  have at_ : (ShaReply.argument heap (sp + word o) 32)[i]'(by rw [wide, ← size]; exact hi) =
      (ShaReply.argument m (sp + word o) 32)[i]'(by rw [wide, ← size]; exact hi) := by
    simp only [eq]
  simp only [ShaReply.argument, List.getElem_ofFn] at at_
  exact (congrArg UInt8.toBitVec at_).trans (value i hi)

/-- Three known words and the bytes behind them make a slice in memory. -/
theorem slice_words {P : Word → Prop} {a b cap : Word} (first : readLE m a 8 = b)
    (second : readLE m (a + 8) 8 = word bytes.length) (third : readLE m (a + 16) 8 = cap)
    (room : bytes.length ≤ cap.toNat ∧ cap.toNat < 2 ^ 63) (span : Span P b bytes.length)
    (value : Stored b bytes m) : SliceAt P m a bytes := by
  subst first third
  exact ⟨second, room, span, slice_stored value (room.1.trans_lt (BitVec.isLt _))⟩

/-- A source for a frame of `n` bytes consists of bytes that the map may rely
on. -/
theorem fixed_source {ptr : Word} {k : Nat} (f : GoFrame p H ⟨sp, depth, n⟩ g I start m)
    (source : Source p H ⟨sp, depth, n⟩ m ptr k) : Span (Fixed p H n sp m) ptr k :=
  ⟨source.1.1, fun i hi => ⟨source.1.2 i hi, source.2.1.2 i hi,
    f.held.off_base (source.2.2.2 i hi) le_rfl⟩⟩

end BtcLean.Impl.ISA.RV64.SigCache
