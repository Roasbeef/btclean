import BtcLean.Impl.ISA.FrameQuad

/-!
  # A hash as four known words

  newTxSigHashes keeps each hash of 32 bytes in its frame and in its result.
  The proofs keep the hash as four known words. This module relates the known
  words to the bytes of the hash. It does not depend on the architecture.

  Checked claims:
  * Memory with the four words of a digest holds the bytes of the hash.
  * A hash among the known words of the result is in the result.
  * Words outside an area are outside each part of the area.
-/

namespace BtcLean.Impl.ISA.SigHashes

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)

/-- Memory with these four words holds the bytes of `hash`. -/
def Digest (w : Nat → Word) (hash : List UInt8) : Prop :=
  ∀ (m : Memory) (a : Word), (∀ i, i < 4 → words m a i = w i) → ShaReply.argument m a 32 = hash

variable {o : Word} {off : Nat} {known known' l : Fields} {w : Nat → Word} {hash : List UInt8}

/-- The words at an address are the words of its bytes. -/
theorem Digest.at (m : Memory) (a : Word) : Digest (words m a) (ShaReply.argument m a 32) :=
  fun _ _ same => argument_words same

/-- The hash at a place with known words. -/
theorem Digest.here (h : Digest w hash) {m : Memory} {a : Word}
    (holds : ∀ f ∈ quad off w, readLE m (a + word f.1) f.2.1 = f.2.2) :
    ShaReply.argument m (a + word off) 32 = hash := h m _ (quad_words holds)

/-- The known words of the result contain `hash` at the offset `off`. -/
def Knows (known : Fields) (off : Nat) (hash : List UInt8) : Prop :=
  ∃ w, (∀ f ∈ quad off w, f ∈ known) ∧ Digest w hash

/-- More known words. -/
theorem Knows.more (h : Knows known off hash) (sub : ∀ f ∈ known, f ∈ known') :
    Knows known' off hash := by
  obtain ⟨w, mem, digest⟩ := h
  exact ⟨w, fun f one => sub f (mem f one), digest⟩

/-- The hash is in the result. -/
theorem Knows.at (h : Knows known off hash) {m : Memory} (holds : Segwit.Holds m o known) :
    ShaReply.argument m (o + word off) 32 = hash := by
  obtain ⟨w, mem, digest⟩ := h
  exact digest.here fun f one => holds f (mem f one)

/-- The words of a list are known words of a longer list. -/
macro (name := partOfKnown) "part_of_known" : tactic =>
  `(tactic| (intro f mem; simp only [List.mem_append] at mem ⊢; tauto))

/-- Words outside an area are outside its parts. -/
theorem avoidPart {off n c k top : Nat} (h : Avoid l [(off, n)] top) (low : off ≤ c)
    (high : c + k ≤ off + n) : Avoid l [(c, k)] top := by
  intro f mem
  obtain ⟨le, gap⟩ := h f mem
  have gap := gap _ (List.mem_singleton_self _)
  refine ⟨le, fun r one => ?_⟩
  obtain rfl := List.mem_singleton.mp one
  dsimp only at gap ⊢
  omega

/-- The four words of another hash are outside an area. -/
theorem avoidQuad {c top : Nat} (h : Avoid l [(off, 32)] top) (fits : c + 32 ≤ top)
    (inner : off + 32 ≤ top) (gap : c + 32 ≤ off ∨ off + 32 ≤ c) :
    Avoid (quad c w ++ l) [(off, 32)] top := by
  intro f mem
  rcases List.mem_append.mp mem with mem | mem
  · simp only [quad, List.mem_cons, List.not_mem_nil, or_false] at mem
    refine ⟨by rcases mem with rfl | rfl | rfl | rfl <;> dsimp only <;> omega, fun r one => ?_⟩
    obtain rfl := List.mem_singleton.mp one
    rcases mem with rfl | rfl | rfl | rfl <;> dsimp only <;> omega
  exact h f mem

end BtcLean.Impl.ISA.SigHashes
