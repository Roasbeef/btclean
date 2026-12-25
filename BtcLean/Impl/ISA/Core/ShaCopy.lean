import BtcLean.Impl.ISA.Core.Bip143.Copy
import BtcLean.Impl.ISA.Core.ShaChanges
import BtcLean.Impl.ISA.StackBlock

/-!
  # Copying a hash context into a stack frame

  Core keeps one context for each tag with the tag prefix already
  absorbed. A tagged hash starts from a copy of that context, which the
  compilers move in thirteen eight-byte words.

  Checked claims:
  * Equal bytes at another address represent the same message.
  * The thirteen words give the frame an equal context and change
    nothing else.
-/

namespace BtcLean.Impl.ISA.Core.Sha

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.StackBlock (spots spotStore)
open Tokenizer (word)
open ShaReply (argument)

variable {m heap : Memory} {a b src dst sp c : Word} {bytes : List UInt8} {n : Nat}

/-- Equal slices agree at every byte. -/
theorem argument_byte {len : Word} (h : argument heap a len = argument m b len) {i : Nat}
    (lt : i < len.toNat) : heap (a + word i) = m (b + word i) := by
  have := congrFun (List.ofFn_injective h) ⟨i, lt⟩
  exact congrArg UInt8.toBitVec this

/-- Equal bytes give equal reads. -/
theorem read_moved (h : ∀ i < n, heap (a + word i) = m (b + word i)) :
    readLE heap a n = readLE m b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [readLE, readLE, ih fun i lt => h i (by omega)]
    exact congrArg (fun x : BitVec 8 => readLE m b n ||| (x.zeroExtend 64 <<< (8 * n)))
      (h n (Nat.lt_succ_self n))

/-- Equal words give equal slices. -/
theorem argument_blocks (small : 8 * n < 2 ^ 64)
    (h : ∀ k < n, readLE heap (a + word (8 * k)) 8 = readLE m (b + word (8 * k)) 8) :
    argument heap a (word (8 * n)) = argument m b (word (8 * n)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ, Bip143.argument_add _ _ _ _ (by omega),
      Bip143.argument_add _ _ _ _ (by omega), ih (by omega) fun k lt => h k (by omega)]
    exact congrArg _ (Bip143.argument_word (h n (Nat.lt_succ_self n)))

/-- A context with the same 104 bytes represents the same message. -/
theorem Buffered.moved (h : Buffered m src bytes)
    (same : argument heap dst 104#64 = argument m src 104#64) : Buffered heap dst bytes := by
  have byte (i : Nat) (lt : i < 104) : heap (dst + word i) = m (src + word i) :=
    argument_byte same lt
  have field (o k : Nat) (fits : o + k ≤ 104) :
      readLE heap (dst + word o) k = readLE m (src + word o) k := by
    refine read_moved fun i lt => ?_
    have := byte (o + i) (by omega)
    rwa [word, BitVec.ofNat_add, ← BitVec.add_assoc, ← BitVec.add_assoc] at this
  refine ⟨?_, (field 96 8 (by decide)).trans h.count, h.fits, fun i hi => ?_⟩
  · rw [← h.state]
    unfold chaining
    congr 1
    funext i
    exact congrArg _ (congrArg _ (field (4 * i.val) 4 (by omega)))
  · have fit : 32 + (pending bytes).length ≤ 104 := by
      rw [pending_length]
      omega
    have := byte (32 + i) (by omega)
    rw [word, BitVec.ofNat_add, ← BitVec.add_assoc, ← BitVec.add_assoc] at this
    exact this.trans (h.buffer i hi)

/-- The offsets of the thirteen words of a context. -/
def contextWords : List Word := [0, 8, 16, 24, 32, 40, 48, 56, 64, 72, 80, 88, 96]

/-- The words at `src` are stored in the frame at the offset `c`. -/
def seeded (m : Memory) (sp c src : Word) : Memory :=
  contextWords.foldl (fun heap o => storeLE 8 heap (sp + (c + o)) (readLE m (src + o) 8)) m

/-- Only the context in the frame changes. -/
theorem seeded_changes (m : Memory) (sp c src : Word) :
    Changes (spots sp [(c, 104)]) m (seeded m sp c src) := by
  have step {a b : Memory} (h : Changes (spots sp [(c, 104)]) a b) (o v : Word)
      (fit : o.toNat + 8 ≤ 104) :
      Changes (spots sp [(c, 104)]) a (storeLE 8 b (sp + (c + o)) v) := by
    refine h.trans (spotStore (r := (c, 104)) (by simp) ?_ b v)
    rwa [BitVec.add_comm c, BitVec.add_sub_cancel]
  unfold seeded contextWords
  simp only [List.foldl_cons, List.foldl_nil]
  iterate 13
    refine step ?_ _ _ (by decide)
  exact Changes.refl

/-- The frame receives a copy of the 104 bytes. -/
theorem seeded_copy (m : Memory) (sp c src : Word) :
    argument (seeded m sp c src) (sp + c) 104#64 = argument m src 104#64 := by
  refine argument_blocks (n := 13) (by decide) fun k lt => ?_
  have at_ (o : Word) : sp + (c + o) = sp + c + o := (BitVec.add_assoc ..).symm
  unfold seeded contextWords
  simp only [List.foldl_cons, List.foldl_nil, at_]
  generalize sp + c = a
  interval_cases k <;>
    simp (disch := decide) only [word, Nat.reduceMul, BitVec.ofNat_eq_ofNat,
      DisjointRead.read_field, Scan.read_eight]

end BtcLean.Impl.ISA.Core.Sha
