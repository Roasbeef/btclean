import BtcLean.Crypto.Hash160
import BtcLean.Impl.ISA.RV64.Hash160
import BtcLean.Impl.ISA.RV64.HashCalls
import BtcLean.Impl.ISA.RV64.HashObject
import BtcLean.Impl.ISA.RV64.HashRoutine
import BtcLean.Impl.ISA.RV64.LoopFrame
import BtcLean.Impl.ISA.RV64.ShaCalls
import BtcLean.Impl.ISA.ScriptStack
import BtcLean.Impl.ISA.Slices

/-!
  # The library contracts as routines of the hash opcodes on RV64

  The proof of the hash opcodes uses one form for every hash function and one
  form for the allocator. This module brings the library contracts into that
  form. Three of the calls go through a trampoline.

  Checked claims:
  * SHA-1, SHA-256, RIPEMD-160 and HASH160 are hash routines.
  * runtime.newobject is an allocator of arrays of 20 and of 32 bytes.
-/

namespace BtcLean.Impl.ISA.RV64.Digest

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {lib : Library} {H : GoHeap} {I : Word → Prop} {start m : Memory}
  {depth fee n : Nat} {bytes digest : List UInt8} {s : State} {r : Nat → Word} {entry a : Word}

/-- The bytes of a digest in memory. -/
theorem digest_bytes (h : ShaReply.argument m a (word n) = digest) (size : digest.length = n) :
    ∀ i < n, m (a + word i) = (digest.getD i 0).toBitVec := fun i lt => by
  rw [slice_byte h (by omega), List.getD_eq_getElem _ _ (by omega)]

/-- The argument of a hash function as a list. -/
theorem _root_.BtcLean.Impl.ISA.RV64.HashEnter.argument
    (h : HashEnter p H I start entry depth bytes s) :
    ShaReply.argument s.mem (s.regs 10) (s.regs 11) = bytes :=
  ShaReply.reads h.size.1 (by have := h.small; omega) h.contents

/-- The trampoline to crypto/sha256.Sum256. -/
theorem sha256_jump (code : Mapped btcdRV64Sha256TrampolineBase btcdRV64Sha256Trampoline m)
    (ex : TextAccess p btcdRV64Sha256TrampolineBase btcdRV64Sha256Trampoline.size) :
    CheckedArrives p ⟨btcdRV64Sha256TrampolineBase, r, m⟩ fun t => t.pc = btcdRV64Sha256Base ∧
      (∀ i, i ≠ 31 → t.regs i = r i) ∧ t.mem = m := by
  rv_block code
  exact ⟨_, .refl, rfl, fun i a => by simp [put, a], rfl⟩

/-- The trampoline to crypto/sha1.Sum. -/
theorem sha1_jump (code : Mapped btcdRV64Sha1SumTrampolineBase btcdRV64Sha1SumTrampoline m)
    (ex : TextAccess p btcdRV64Sha1SumTrampolineBase btcdRV64Sha1SumTrampoline.size) :
    CheckedArrives p ⟨btcdRV64Sha1SumTrampolineBase, r, m⟩ fun t => t.pc = btcdRV64Sha1SumBase ∧
      (∀ i, i ≠ 31 → t.regs i = r i) ∧ t.mem = m := by
  rv_block code
  exact ⟨_, .refl, rfl, fun i a => by simp [put, a], rfl⟩

/-- The trampoline to runtime.newobject. -/
theorem object_jump
    (code : Mapped btcdRV64NewObjectTrampolineBase btcdRV64NewObjectTrampoline m)
    (ex : TextAccess p btcdRV64NewObjectTrampolineBase btcdRV64NewObjectTrampoline.size) :
    CheckedArrives p ⟨btcdRV64NewObjectTrampolineBase, r, m⟩ fun t =>
      t.pc = btcdRV64NewObjectBase ∧ (∀ i, i ≠ 31 → t.regs i = r i) ∧ t.mem = m := by
  rv_block code
  exact ⟨_, .refl, rfl, fun i a => by simp [put, a], rfl⟩

/-- A trampoline before a hash function changes nothing. -/
theorem hash_moved {target : Word} (h : HashEnter p H I start entry depth bytes s) {t : State}
    (pc : t.pc = target) (regs : ∀ i, i ≠ 31 → t.regs i = s.regs i) (mem : t.mem = s.mem) :
    HashEnter p H I start target depth bytes t := by
  obtain ⟨q, r, m⟩ := s
  obtain ⟨q', r', m'⟩ := t
  dsimp only at pc regs mem
  subst mem
  refine ⟨pc, ?_, ?_, ?_, ?_, ?_, h.small⟩ <;> dsimp only
  · rw [regs 1 (by decide)]
    exact h.even
  · rw [regs 2 (by decide), regs 27 (by decide)]
    exact h.frame
  · rw [regs 2 (by decide), regs 10 (by decide)]
    exact h.source
  · rw [regs 10 (by decide)]
    exact h.contents
  rw [regs 11 (by decide), regs 12 (by decide)]
  exact h.size

/-- A trampoline to a hash routine is a hash routine. -/
theorem _root_.BtcLean.Impl.ISA.RV64.HashRoutine.jump {target : Word} {wide : Nat}
    {hash : List UInt8 → List UInt8} (run : HashRoutine p lib H I start target wide depth fee hash)
    (step : ∀ r m, (∀ x, I x → m x = start x) → CheckedArrives p ⟨entry, r, m⟩ fun t =>
      t.pc = target ∧ (∀ i, i ≠ 31 → t.regs i = r i) ∧ t.mem = m) :
    HashRoutine p lib H I start entry wide depth fee hash := by
  intro ⟨q, r, m⟩ bytes out h room k
  obtain rfl : q = entry := h.pc
  refine .block (step r m h.frame.same) fun t ⟨pc, regs, mem⟩ => ?_
  refine run t bytes out (hash_moved h pc regs mem) (by rw [mem]; exact room)
    fun u ⟨back, sp, g⟩ digest spent => ?_
  rw [regs 2 (by decide)] at sp digest spent
  rw [mem] at spent
  exact k u ⟨back.trans (regs 1 (by decide)), sp, g.trans (regs 27 (by decide))⟩ digest spent

/-- crypto/sha256.Sum256 is a hash routine. -/
theorem sha256_routine (calls : ShaCalls p lib H depth fee)
    (text : Linked p I start (btcdRV64Sha256Base, btcdRV64Sha256))
    (jump : Linked p I start (btcdRV64Sha256TrampolineBase, btcdRV64Sha256Trampoline)) :
    HashRoutine p lib H I start btcdRV64Sha256TrampolineBase 32 depth 0 Sha256.sha256 := by
  refine .jump (target := btcdRV64Sha256Base) (fun s bytes out h _ k => ?_) fun r m same =>
    sha256_jump (fun i hi => (same _ (jump.2.1.2 i hi)).trans (jump.2.2 i hi)) jump.1
  exact (calls.single I start bytes s ⟨h.pc, text.now h.frame, h.even, h.frame⟩
    (by have := h.small; omega) h.size.1 h.size.2.1 h.source h.argument).run
    fun t ⟨back, digest, effect⟩ => k t back
      (digest_bytes digest (Sha256.sha256_length _)) effect.spent

/-- crypto/sha1.Sum is a hash routine. -/
theorem sha1_routine (calls : HashCalls p lib H depth fee)
    (text : Linked p I start (btcdRV64Sha1SumBase, btcdRV64Sha1Sum))
    (jump : Linked p I start (btcdRV64Sha1SumTrampolineBase, btcdRV64Sha1SumTrampoline)) :
    HashRoutine p lib H I start btcdRV64Sha1SumTrampolineBase 20 depth fee Sha1.sha1 := by
  refine .jump (target := btcdRV64Sha1SumBase) (fun s bytes out h room k => ?_) fun r m same =>
    sha1_jump (fun i hi => (same _ (jump.2.1.2 i hi)).trans (jump.2.2 i hi)) jump.1
  exact (calls.sha1 I start bytes s ⟨h.pc, text.now h.frame, h.even, h.frame⟩ h.small h.size.1
    h.size.2.1 h.size.2.2 h.source h.argument room).run
    fun t ⟨back, digest, spent⟩ => k t back (digest_bytes digest (Sha1.sha1_length _)) spent

/-- scriptcrypto.Ripemd160 is a hash routine. -/
theorem ripemd_routine (calls : HashCalls p lib H depth fee)
    (text : Linked p I start (btcdRV64Ripemd160Base, btcdRV64Ripemd160)) :
    HashRoutine p lib H I start btcdRV64Ripemd160Base 20 depth fee Ripemd160.ripemd160 := by
  intro s bytes out h room k
  exact (calls.ripemd I start bytes s ⟨h.pc, text.now h.frame, h.even, h.frame⟩ h.small h.size.1
    h.size.2.1 h.size.2.2 h.source h.argument room).run
    fun t ⟨back, digest, spent⟩ => k t back (digest_bytes digest (Ripemd160.ripemd160_length _))
      spent

/-- scriptcrypto.Hash160 is a hash routine. -/
theorem hash160_routine (calls : Hashes160 p lib H depth fee)
    (text : Linked p I start (btcdRV64Hash160Base, btcdRV64Hash160)) :
    HashRoutine p lib H I start btcdRV64Hash160Base 20 depth fee Hash160.hash160 := by
  intro s bytes out h room k
  have fr := h.frame
  refine calls.enter (bytes := bytes) {
    pc := h.pc
    loaded := text.now fr
    even := h.even
    size := h.size
    input := ⟨h.source.2.1, h.source.1⟩
    contents := h.contents
    spill := ⟨fr.held.high fr.held.write (by decide : 8 + 48 ≤ 64),
      fr.held.high fr.held.read (by decide : 8 + 48 ≤ 64)⟩
    apart := fr.held.apart h.source.2.2 (by decide : 8 + 48 ≤ 64)
    aligned := fr.aligned
    stack := ⟨fr.held.deep, fr.guard.2.1, by rw [fr.read fr.guard.2.2]; exact fr.bound⟩ }
    room fun t reply => k t ⟨reply.pc, reply.stack, reply.thread⟩ reply.digest
      ⟨reply.grown, fun x safe off => reply.kept x safe ?_⟩
  exact (show 48 ≤ 56 by decide).trans (off _ (.head _))

/-- runtime.newobject is an allocator of arrays of 20 bytes. -/
theorem array_twenty (make : CreatesHash p lib H)
    (text : Linked p I start (btcdRV64NewObjectBase, btcdRV64NewObject))
    (jump : Linked p I start (btcdRV64NewObjectTrampolineBase, btcdRV64NewObjectTrampoline))
    (type : Constant p I start (btcdRV64DigestTypeBase, btcdRV64DigestType)) :
    ArrayRoutine p lib H I start btcdRV64DigestTypeBase 20 := by
  intro ⟨q, r, m⟩ d out pc even fr ten room k
  dsimp only at pc even fr ten room k
  subst pc
  refine .block (object_jump (jump.now fr) jump.1) fun ⟨_, r1, m1⟩ ⟨pc1, regs, mem1⟩ => ?_
  dsimp only at pc1 regs mem1
  subst pc1 mem1
  refine make.enter (s := ⟨btcdRV64NewObjectBase, r1, m1⟩) ⟨rfl, text.now fr, by
    dsimp only; rw [regs 1 (by decide)]; exact even, ⟨(regs 10 (by decide)).trans ten,
      type.now fr⟩, type.1⟩ room fun t reply => ?_
  have kept := reply.kept
  have back := reply.pc
  have sp := reply.stack
  have g := reply.thread
  dsimp only at kept back sp g
  rw [regs 2 (by decide)] at kept sp
  exact k t ⟨back.trans (regs 1 (by decide)), sp, g.trans (regs 27 (by decide))⟩ reply.read
    reply.write reply.fresh reply.live ⟨reply.grown, fun x safe off => kept x safe
      (off _ (.head _))⟩

/-- It is also an allocator of arrays of 32 bytes. -/
theorem array_wide (calls : HashCalls p lib H depth fee)
    (text : Linked p I start (btcdRV64NewObjectBase, btcdRV64NewObject))
    (jump : Linked p I start (btcdRV64NewObjectTrampolineBase, btcdRV64NewObjectTrampoline))
    (type : Constant p I start (btcdRV64Bytes32TypeBase, btcdRV64Bytes32Type)) :
    ArrayRoutine p lib H I start btcdRV64Bytes32TypeBase 32 := by
  intro ⟨q, r, m⟩ d out pc even fr ten room k
  dsimp only at pc even fr ten room k
  subst pc
  refine .block (object_jump (jump.now fr) jump.1) fun ⟨_, r1, m1⟩ ⟨pc1, regs, mem1⟩ => ?_
  dsimp only at pc1 regs mem1
  subst pc1 mem1
  refine (calls.create I start d ⟨btcdRV64NewObjectBase, r1, m1⟩ ⟨rfl, text.now fr, by
    dsimp only; rw [regs 1 (by decide)]; exact even, by
      dsimp only; rw [regs 2 (by decide), regs 27 (by decide)]; exact fr⟩
    ((regs 10 (by decide)).trans ten) type room).run
    fun t ⟨⟨back, sp, g⟩, read, write, fresh, live, spent⟩ => ?_
  dsimp only at back sp g spent fresh
  rw [regs 2 (by decide)] at sp spent
  exact k t ⟨back.trans (regs 1 (by decide)), sp, g.trans (regs 27 (by decide))⟩ read write fresh
    live spent

end BtcLean.Impl.ISA.RV64.Digest
