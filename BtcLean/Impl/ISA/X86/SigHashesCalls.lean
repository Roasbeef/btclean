import BtcLean.Impl.ISA.X86.SigHashesFill
import BtcLean.Impl.ISA.X86.TreeSteps

/-!
  # The calls of newTxSigHashes on x86-64

  newTxSigHashes calls the five hash functions and Sum256. Each call returns 32
  bytes at the stack pointer. The proof keeps them as four words, and records
  which hash the four words are.

  Checked claims:
  * After a call the four words of the hash are known words of the frame.
  * Sum256 hashes a hash that is already in the result.
-/

namespace BtcLean.Impl.ISA.X86.SigHashes

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Taproot

/-- Memory with these four words holds the bytes of `hash`. -/
def Digest (w : Nat → Word) (hash : List UInt8) : Prop :=
  ∀ (m : Memory) (a : Word), (∀ i, i < 4 → words m a i = w i) → ShaReply.argument m a 32 = hash

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g o b ret : Word}
  {depth cost more e fee most n off : Nat} {I : Word → Prop} {start : Memory} {s t : State}
  {l known : Fields} {w : Nat → Word} {hash : List UInt8} {post : State → Prop}

/-- The words at an address are the words of its bytes. -/
theorem Digest.at (m : Memory) (a : Word) : Digest (words m a) (ShaReply.argument m a 32) :=
  fun _ _ same => argument_words same

/-- The hash at a place with known words. -/
theorem Digest.here (h : Digest w hash) {m : Memory} {a : Word}
    (holds : ∀ f ∈ quad off w, readLE m (a + word f.1) f.2.1 = f.2.2) :
    ShaReply.argument m (a + word off) 32 = hash := h m _ (quad_words holds)

namespace Filling

/-- A callee that writes to the result area returned. -/
theorem answer {c : State → Prop}
    (h : Filling p H sp g depth I start o c l known cost s) (back : Runs ret sp g t)
    (effect : GoEffect p writerAssert H sp [(sp, n)] more s.mem t.mem)
    (avoid : Avoid l [(0, n)] 320) (small : n ≤ 288) :
    Filling p H sp g depth I start o (Runs ret sp g) (quad 0 (words t.mem sp) ++ l) known
      (cost + more) t := by
  have next : ObjectSeat writerAssert p H ⟨sp, depth, 320⟩ g I start bodyArea o 256 l known
      (cost + more) t.mem := h.seat.step (rs := [(0, n)])
    (by simpa [GoLocals.parts, word] using effect) avoid
    (fun r mem => by
      obtain rfl := List.mem_singleton.mp mem
      exact ⟨(0, 288), .head _, Nat.le_refl _, by dsimp only; omega⟩)
    (fun r mem => by
      obtain rfl := List.mem_singleton.mp mem
      dsimp only
      omega)
  have seen := next.locals.known 0 (by dsimp only; omega)
  rw [show (⟨sp, depth, 320⟩ : StackArea).sp + word 0 = sp from BitVec.add_zero _] at seen
  exact ⟨back, { next with locals := seen }⟩

/-- A call of a hash function. -/
theorem call (h : Filling p H sp g depth I start o (Calls b ret sp g) l known cost s)
    (run : Served p lib (Hashed p H sp g ret n hash more s) s) (avoid : Avoid l [(0, n)] 320)
    (small : n ≤ 288)
    (next : ∀ t w, Digest w hash → Filling p H sp g depth I start o (Runs ret sp g)
      (quad 0 w ++ l) known (cost + more) t → Served p lib post t) : Served p lib post s :=
  run.bind fun t ⟨back, bytes, effect⟩ =>
    next t _ (bytes ▸ .at t.mem sp) (h.answer back effect avoid small)

/-- The function may take more from the heap. -/
theorem spend {c : State → Prop} (h : Filling p H sp g depth I start o c l known cost s)
    {next : Nat} (le : cost ≤ next) : Filling p H sp g depth I start o c l known next s :=
  { h with seat := { h.seat with locals := { h.seat.locals with
    effect := h.seat.locals.effect.weaken le } } }

/-- The callee sees the frame of the function. -/
theorem lent {c : State → Prop} (h : Filling p H sp g depth I start o c l known cost s)
    (top : Nat) (fits : top ≤ 320) : GoFrame p H ⟨sp, depth, top⟩ g I s.mem s.mem :=
  h.seat.locals.frame.rebase.enter (Nat.le_refl _) fits

/-- Sum256 hashes a hash of the result. -/
theorem sum (h : Filling p H sp g depth I start o (Calls btcdAMD64Sha256Base ret sp g) l known
      cost s) (tools : ShaCalls p lib H e fee)
    (code : Linked p I start (btcdAMD64Sha256Base, btcdAMD64Sha256)) (deep : 8 + e ≤ depth)
    (r0 : s.regs 0 = o + word off) (r3 : s.regs 3 = 32) (r1 : s.regs 1 = 32)
    (mem : ∀ f ∈ quad off w, f ∈ known) (inner : off + 32 ≤ 256) (holds : Digest w hash)
    (avoid : Avoid l [(0, 56)] 320)
    (next : ∀ t w', Digest w' (Sha256.sha256 hash) → Filling p H sp g depth I start o
      (Runs ret sp g) (quad 0 w' ++ l) known cost t → Served p lib post t) :
    Served p lib post s := by
  have frame := h.seat.locals.frame
  have object := h.seat.object
  have bytes : ShaReply.argument s.mem (o + word off) 32 = hash :=
    holds.here fun f one => h.seat.holds f (mem f one)
  have size : hash.length = 32 := by
    rw [← bytes]
    simp [ShaReply.argument]
  refine (tools.single I start hash s (h.run.enter frame code deep (by decide)) (by omega)
    (by rw [r3, size]; rfl) (by rw [r1, size]; decide)
    (by rw [r0, size]; exact h.run.source frame deep (by decide) ⟨object.read.field off 32 inner,
      object.safe.field off 32 inner, object.off.field off 32 inner⟩)
    (by rw [r0, r3]; exact bytes)).run fun t ⟨back, digest, effect⟩ => ?_
  rw [h.run.up] at digest
  have effect := h.run.effect (qs := []) frame (by omega) effect
  refine next t _ (digest ▸ .at t.mem sp) (h.answer (n := 56) (more := 0) (h.run.back back)
    (by simpa [GoLocals.parts, word] using effect) avoid (by decide))

end Filling

end BtcLean.Impl.ISA.X86.SigHashes
